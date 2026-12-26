import PackOpNorm

/-!
# Operator norm from extensions of diagonal blocks

Each occupied fibre may use a different extension to the ambient square matrix.
The codomain of the label map need not be finite.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open WithLp

theorem fiber_norm_le {U W : Type} [Fintype U] [DecidableEq U]
    (p : U → W) (A : Block U) (b : ℝ) (hb : 0 ≤ b)
    (hz : ∀ i j, p i ≠ p j → A i j = 0)
    (hc : ∀ i, ∃ B : Block U, ‖B‖ ≤ b ∧ ∀ j k, p j = p i → p k = p i → A j k = B j k) :
    ‖A‖ ≤ b := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  change ‖toLp 2 (A.mulVec (ofLp v))‖ ≤ b * ‖v‖
  have hm : ∀ i ∈ (Finset.univ : Finset U), p i ∈ Finset.univ.image p :=
    fun _ => Finset.mem_image_of_mem p
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_fiberwise_of_maps_to hm,
    ← Finset.sum_fiberwise_of_maps_to hm (fun i => ‖v i‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨B, hB, hAB⟩ := hc i
  let w : U → ℂ := fun k => if p k = p i then v k else 0
  have hw : ‖toLp 2 w‖ ^ 2 = ∑ k ∈ Finset.univ.filter (fun j => p j = p i), ‖v k‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, w, Finset.sum_filter, apply_ite]
  have hmul (j : U) (hj : p j = p i) : A.mulVec (ofLp v) j = B.mulVec w j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : p k = p i
    · simp [w, hk, hAB j k hj hk]
    · simp [w, hk, hz j k (fun he => hk (he.symm.trans hj))]
  have hsq : ‖toLp 2 (B.mulVec w)‖ ^ 2 ≤ (b * ‖toLp 2 w‖) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr
      ((Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
  rw [mul_pow, hw, EuclideanSpace.norm_sq_eq] at hsq
  refine le_trans ?_ hsq
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun j => p j = p i) Finset.univ) (fun _ _ _ => sq_nonneg _))
  refine Finset.sum_le_sum fun j hj => ?_
  exact le_of_eq (congrArg (fun z : ℂ => ‖z‖ ^ 2) (hmul j (Finset.mem_filter.mp hj).2))

end IsingStability.Stopped
