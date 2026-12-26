import PositiveTraceNorm
import BlockChart

/-!
# The Euclidean operator norm of a finite diagonal family

The squared Euclidean norm is the sum over the classical slices.
Testing one slice gives the reverse bound. No Hermiticity is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open WithLp
noncomputable section

variable {U W : Type} [Fintype U] [Fintype W]

theorem slice_norm_sq (v : U × W → ℂ) :
    ‖toLp 2 v‖ ^ 2 = ∑ u, ‖toLp 2 (fun i => v (u, i))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

variable [DecidableEq U] [DecidableEq W]

omit [DecidableEq W] in
theorem pack_mulVec_slice (y : U → Block W) (v : U × W → ℂ) (u : U) :
    (fun i => (packBlocks y).mulVec v (u, i)) = (y u).mulVec (fun j => v (u, j)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, packBlocks_apply, ite_mul]

theorem pack_opNorm_le (y : U → Block W) {b : ℝ} (hb : 0 ≤ b) (h : ∀ u, ‖y u‖ ≤ b) :
    ‖packBlocks y‖ ≤ b := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
  change ‖toLp 2 ((packBlocks y).mulVec v)‖ ≤ b * ‖toLp 2 (ofLp v)‖
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, slice_norm_sq,
    slice_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [pack_mulVec_slice, ← mul_pow]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
    ((Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (h u) (norm_nonneg _)))

theorem le_pack_opNorm (y : U → Block W) (u : U) : ‖y u‖ ≤ ‖packBlocks y‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (y u)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let w : U × W → ℂ := fun p => if p.1 = u then v p.2 else 0
  have hw : ‖toLp 2 w‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, w, apply_ite]
  have h := Matrix.l2_opNorm_mulVec (packBlocks y) w
  rw [hw] at h
  refine le_trans ?_ h
  change ‖toLp 2 ((y u).mulVec v)‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), slice_norm_sq]
  refine le_trans ?_ (Finset.single_le_sum (fun z _ => sq_nonneg _) (Finset.mem_univ u))
  rw [pack_mulVec_slice]
  simp [w]

theorem pack_opNorm_attains [Nonempty U] (y : U → Block W) :
    ∃ u : U, ‖packBlocks y‖ = ‖y u‖ ∧ ∀ z, ‖y z‖ ≤ ‖y u‖ := by
  obtain ⟨u, _, h⟩ := Finset.exists_max_image Finset.univ (fun z => ‖y z‖) Finset.univ_nonempty
  have hm : ∀ z, ‖y z‖ ≤ ‖y u‖ := fun z => h z (Finset.mem_univ z)
  exact ⟨u, le_antisymm (pack_opNorm_le y (norm_nonneg _) hm) (le_pack_opNorm y u), hm⟩

end
end IsingStability.Stopped
