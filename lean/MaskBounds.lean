import MaskActive

/-! # Entry masks and uniform decay for both restricted generators

The dephasing estimate uses one Z jump. The other two estimates use
one active-site dissipator with its gain blocked by spin or frequency.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

open scoped Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

theorem spinMask_stable (k : ↥A) : MaskStable A (fun σ τ => σ k ≠ τ k) := by
  intro i σ τ
  exact not_congr (fullFlip_agree _ _ _ _)

theorem spinMask_decay (hk : 0 ≤ κ) (k : ↥A)
    (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask (fun σ τ : Spin ↥A => σ k ≠ τ k)
      (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      Real.exp (-(2*κ)*t) := by
  let p (σ τ : Spin ↥A) := σ k ≠ τ k
  let Z (i : ↥A) := dissipator (pauliZ (fun σ : Spin ↥A => σ i))
  let M := (∑ i : ↥(activeSites A), activeGenerator J h β A i) +
    κ • ∑ i ∈ Finset.univ.erase k, Z i
  have hM : IsGKLS M := .add (.sum _ _ fun i _ => activeGenerator_gkls J h β A i)
    (.scale hk (.sum _ _ fun _ _ => .jump _))
  have he : regionSubsystem J h β κ A = M + κ • Z k := by
    unfold M
    rw [add_assoc,← smul_add, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    rfl
  refine (mask_damped_decay _ _ M hM (fun _ => 0) (fun _ => le_rfl) (2*κ) ?_ O t ht).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le ((spinMask_norm k O).trans hO))
  intro Y
  have hz : κ • observableDual (Z k) (pairMask p Y) = -((2*κ) • pairMask p Y) := by
    ext σ τ
    by_cases hs : σ k = τ k
    · simp [Z,mask_Z_entry,p,pairMask_apply,hs]
    · simp [Z,mask_Z_entry,p,pairMask_apply,hs]
      ring
  rw [mask_region_comm _ _ _ _ _ _ (spinMask_stable _ k),he,dual_add,LinearMap.add_apply,
    dual_smul,LinearMap.smul_apply,hz]
  simp [sub_eq_add_neg,p]

theorem activeMask_decay (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (i : ↥(activeSites A)) (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask (fun σ τ : Spin ↥A => σ (activeIndex A i) ≠ τ (activeIndex A i))
      (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      Real.exp (-rateFloor d J h β*t) := by
  exact (mask_active_decay J h β κ A hL hJ hb hk i _ (spinMask_stable A (activeIndex A i))
    (fun _ _ hn he => hn he.1) O t ht).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le ((spinMask_norm _ O).trans hO))

theorem regionField_active_flip (i : ↥(activeSites A)) (σ : Spin ↥A) :
    regionField A (fullFlip (activeIndex A i) σ) = regionField A σ := by
  refine frozenField_of_boundary _ _ A ?_
  intro k hk
  obtain ⟨ha,hi⟩ := Finset.mem_sdiff.mp hk
  let j : ↥A := ⟨k,ha⟩
  have hn : j ≠ activeIndex A i := fun he =>
    hi ((show k = i.val from congrArg Subtype.val he).symm ▸ i.property)
  rw [regionExtend_mem A _ j,regionExtend_mem A _ j]
  exact Function.update_of_ne hn _ _

theorem fieldMask_stable (i : ↥(activeSites A)) : MaskStable A
    (fun σ τ => regionInside A σ = regionInside A τ ∧ regionField A σ i ≠ regionField A τ i) := by
  intro j σ τ
  dsimp only
  rw [regionField_active_flip,regionField_active_flip]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => funext fun k => (fullFlip_agree (activeIndex A j) (activeIndex A k) σ τ).mp (congrFun h k),
    fun h => funext fun k => (fullFlip_agree (activeIndex A j) (activeIndex A k) σ τ).mpr (congrFun h k)⟩

theorem fieldMask_decay (hL : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (i : ↥(activeSites A)) (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
      regionField A σ i ≠ regionField A τ i)
      (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      2 * Real.exp (-rateFloor d J h β*t) := by
  refine (mask_active_decay J h β κ A hL hJ.le hb hk i _ (fieldMask_stable A i)
    (fun σ τ hn he => regionLoss_ne_field J h A i σ τ hJ hn.1 hn.2 he.2) O t ht).trans ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((fieldMask_norm A i O).trans
    (mul_le_of_le_one_right (by norm_num) hO)) (Real.exp_pos _).le

end
end IsingStability.Stopped

