import RegionChannel
import FiberNorm
import FrozenLimit

/-! # Common permutation extensions of the field blocks -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

def regionToggle (x y : Spin ↥(activeSites A)) (σ : Spin ↥A) : Spin ↥A :=
  fun j => if hj : j.val ∈ activeSites A then
    if x ⟨j.val,hj⟩ = y ⟨j.val,hj⟩ then σ j else !(σ j) else σ j

theorem regionToggle_twice (x y : Spin ↥(activeSites A)) :
    Function.Involutive (regionToggle A x y) := by
  intro σ
  funext j
  by_cases hj : j.val ∈ activeSites A
  · by_cases he : x ⟨j.val,hj⟩ = y ⟨j.val,hj⟩ <;> simp [regionToggle,hj,he]
  simp [regionToggle,hj]

def regionShift (x y : Spin ↥(activeSites A)) : Spin ↥A ≃ Spin ↥A :=
  (regionToggle_twice A x y).toPerm _

theorem regionShift_write (x y : Spin ↥(activeSites A)) (σ : Spin ↥A)
    (he : regionInside A σ = x) :
    (regionShift A x y).symm σ = regionWrite A σ y := by
  change regionToggle A x y σ = regionJoin A (regionExtend A σ) y
  funext j
  by_cases hj : j.val ∈ activeSites A
  · let k : ↥(activeSites A) := ⟨j.val,hj⟩
    have hx : σ j = x k := congrFun he k
    have hy : regionJoin A (regionExtend A σ) y j = y k :=
      regionJoin_active A (regionExtend A σ) y k
    rw [hy,regionToggle,dite_eq_left hj,hx]
    change (if x k = y k then x k else !(x k)) = y k
    cases x k <;> cases y k <;> decide
  rw [regionJoin_boundary A _ _ j hj, regionExtend_mem]
  simp [regionToggle,hj]

theorem regionFiber_bound (hl : 3 ≤ L) (hm : SectorMatch κ A p)
    (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) :
    ‖pairMask (fun σ τ => p σ = p τ)
        (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O) -
      sectorTest J h β A p O‖ ≤ 2 * frozenWorst J h β A t := by
  refine fiber_norm_le p _ _ (mul_nonneg (by norm_num) (frozenWorst_nonneg _ _ _ _ _)) ?_ ?_
  · intro σ τ hn
    simp [pairMask_apply,sectorTest_apply,hn]
  intro u
  let x := regionInside A u
  let v := regionExtend A u
  let a := fun y => frozenKernel J h β (activeSites A) v t x y -
    frozenGibbs J h β (activeSites A) v y
  refine ⟨∑ y, a y • relabelBlock (regionShift A x y) O,?_,?_⟩
  · calc
      _ ≤ ∑ y, |a y| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_smul,Real.norm_eq_abs,relabelBlock_norm]
        exact mul_le_of_le_one_right (abs_nonneg _) hO
      _ = 2 * frozenTV J h β (activeSites A) v t x := by unfold frozenTV; dsimp [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (frozenTV_le_worst J h β v A t x) (by norm_num)
  intro σ τ hσ hτ
  have he := hσ.trans hτ.symm
  obtain ⟨hi,hf,_⟩ := hm σ u hσ
  rw [Matrix.sub_apply,pairMask_apply,sectorTest_apply,ite_eq_left he,ite_eq_left he,
    regionFlow_match J h β κ A p hm t O σ τ he,← Finset.sum_sub_distrib,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply,relabelBlock_apply,regionShift_write A _ _ σ hi,
    regionShift_write A _ _ τ (hm τ u hτ).1,← sub_smul,hi,
    frozenKernel_of_field J h β _ (regionExtend A σ) v hf,
    frozenGibbs_of_field J h β _ (regionExtend A σ) v hf hl]

end
end IsingStability.Stopped

