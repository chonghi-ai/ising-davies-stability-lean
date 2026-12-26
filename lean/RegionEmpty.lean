import RegionFormula
import FullPinch

/-! # Empty interior including the empty region -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

variable (ha : activeSites A = ∅)
include ha

theorem inside_unique (x y : Spin ↥(activeSites A)) : x = y := by
  funext i
  exact (Finset.notMem_empty i.val (ha ▸ i.property)).elim

theorem empty_frozenWorst (t : ℝ) (ht : 0 ≤ t) : frozenWorst J h β A t = 0 := by
  refine le_antisymm (frozenWorst_le J h β A t 0 fun τ x => ?_) (frozenWorst_nonneg _ _ _ _ _)
  have he (y : Spin ↥(activeSites A)) :
      frozenKernel J h β (activeSites A) τ t x y = frozenGibbs J h β (activeSites A) τ y := by
    have h1 := frozenKernel_sum J h β (activeSites A) τ t ht x
    have h2 := frozenGibbs_sum J h β (activeSites A) τ
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)
      (fun z _ hne => (hne (inside_unique A ha z y)).elim)] at h1 h2
    exact h1.trans h2.symm
  simp [frozenTV,he]

theorem empty_regionSubsystem : regionSubsystem J h β 0 A = 0 := by
  rw [regionSubsystem,zero_smul,add_zero]
  exact Finset.sum_eq_zero fun i _ => (Finset.notMem_empty i.val (ha ▸ i.property)).elim

theorem empty_sectorTest {W : Type} (p : Spin ↥A → W) (O : Block (Spin ↥A)) :
    sectorTest J h β A p O = pairMask (fun σ τ => p σ = p τ) O := by
  ext σ τ
  have hw (s : Spin ↥A) (y) : regionWrite A s y = s := by
    rw [inside_unique A ha y (regionInside A s)]
    exact regionJoin_self A s
  simp only [sectorTest_apply,hw,← Finset.sum_smul,frozenGibbs_sum,one_smul,pairMask_apply]

theorem empty_regionXi (M : Block (Spin ↥A)) :
    regionXi J h β A id M = spinPinch Finset.univ M ∧
    regionXi J h β A (fieldLabel A) M = M := by
  have hu {W : Type} (p : Spin ↥A → W) (i j : Spin ↥A) :
      regionXi J h β A p M i j = if p j = p i then M i j else 0 := by
    rw [regionXi,observableDual_apply,empty_sectorTest J h β A ha]
    have he : pairMask (fun σ τ => p σ = p τ) (Matrix.single j i (1 : ℂ)) =
        if p j = p i then Matrix.single j i 1 else 0 := by
      ext u v
      by_cases h : p j = p i <;> simp [h,pairMask_apply,Matrix.single_apply] <;> grind
    rw [he]
    split <;> simp [matrixTrace_single_mul]
  constructor
  · rw [fullPinch_eq_diag]
    ext i j
    by_cases he : i = j <;> simp [hu,he,Ne.symm]
  · ext i j
    have hf : regionField A j = regionField A i := by
      funext k
      exact (Finset.notMem_empty k.val (ha ▸ k.property)).elim
    rw [hu,ite_eq_left (show fieldLabel A j = fieldLabel A i from
      Prod.ext (inside_unique A ha _ _) hf)]

end
end IsingStability.Stopped

