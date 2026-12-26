import RegionResults

/-! # Entry formulas for the two limit channels -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

theorem regionXi_expand {W : Type} (p : Spin ↥A → W) (M : Block (Spin ↥A)) :
    regionXi J h β A p M =
      ∑ σ, ∑ τ, M σ τ • regionXi J h β A p (Matrix.single σ τ 1) := by
  conv => lhs; rw [block_decompose M]
  simp only [map_sum,regionXi,dual_map_csmul]

theorem regionXi_spin_formula (hl : 3 ≤ L) (M : Block (Spin ↥A)) :
    regionXi J h β A id M = ∑ σ, M σ σ •
      pairedGibbs J h β A (regionExtend A σ) (regionExtend A σ) := by
  rw [regionXi_expand]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · rw [regionXi_unit J h β 0 A id hl (spinLabel_match 0 A),ite_eq_left rfl]
  · intro τ _ hn
    rw [regionXi_unit J h β 0 A id hl (spinLabel_match 0 A),ite_eq_right (show id τ ≠ id σ from hn),smul_zero]
  · simp

theorem regionWrite_join (τ : Spin (TorusSite d L)) (x y : Spin ↥(activeSites A)) :
    regionWrite A (regionJoin A τ x) y = regionJoin A τ y := by
  funext j
  unfold regionWrite
  by_cases hj : j.val ∈ activeSites A
  · let k : ↥(activeSites A) := ⟨j.val,hj⟩
    exact (regionJoin_active A _ y k).trans (regionJoin_active A τ y k).symm
  rw [regionJoin_boundary A _ _ j hj,regionExtend_mem,regionJoin_boundary A _ _ j hj,
    regionJoin_boundary A _ _ j hj]

theorem regionXi_field_formula (hl : 3 ≤ L)
    (τ υ : Spin (TorusSite d L)) (x z : Spin ↥(activeSites A)) :
    regionXi J h β A (fieldLabel A) (Matrix.single (regionJoin A τ x) (regionJoin A υ z) 1) =
      if x = z ∧ frozenField (activeSites A) τ = frozenField (activeSites A) υ then
        pairedGibbs J h β A τ υ else 0 := by
  rw [regionXi_unit J h β 0 A _ hl (fieldLabel_match A)]
  have he : pairedGibbs J h β A (regionExtend A (regionJoin A τ x))
      (regionExtend A (regionJoin A υ z)) = pairedGibbs J h β A τ υ := by
    rw [pairedGibbs_sum,pairedGibbs_sum,frozenGibbs_of_field J h β _
      (regionExtend A (regionJoin A τ x)) τ (regionField_join A τ x) hl]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show regionJoin A (regionExtend A (regionJoin A τ x)) y = _ from regionWrite_join A τ x y,
      show regionJoin A (regionExtend A (regionJoin A υ z)) y = _ from regionWrite_join A υ z y]
  rw [he]
  simp only [fieldLabel,regionInside_join,regionField_join,Prod.mk.injEq]
  simp [eq_comm]

end
end IsingStability.Stopped

