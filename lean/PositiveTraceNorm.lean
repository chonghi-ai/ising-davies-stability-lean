import MatrixCone
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
# A positive block tested against an arbitrary observable

Use the Euclidean operator norm. Diagonalizing the block leaves the norm
of the observable unchanged. Each eigenvalue is nonnegative by the
quadratic form condition, so the bound has constant one even for an
unnormalized block, including the zero block.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem trace_conj_unitary (V : unitary (Matrix U U ℂ)) (A : Matrix U U ℂ) :
    (Unitary.conjStarAlgAut ℂ _ V A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem opNorm_conj_unitary (V : unitary (Matrix U U ℂ)) (A : Matrix U U ℂ) :
    ‖Unitary.conjStarAlgAut ℂ _ V A‖ = ‖A‖ := by
  exact (CStarRing.norm_mul_coe_unitary ((V : Matrix U U ℂ) * A) (star V)).trans
    (CStarRing.norm_coe_unitary_mul V A)

theorem psd_eigenvalue_nonneg (M : Matrix U U ℂ) (hM : psd M)
    (h : M.IsHermitian) (i : U) : 0 ≤ h.eigenvalues i := by
  rw [h.eigenvalues_eq]
  have hq := hM.2 (h.eigenvectorBasis i)
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, ← mul_assoc]
  exact hq

theorem diagonal_trace_mul_bound (r : U → ℝ) (hr : ∀ i, 0 ≤ r i) (A : Matrix U U ℂ) :
    ‖(Matrix.diagonal (fun i => (r i : ℂ)) * A).trace‖ ≤ (∑ i, r i) * ‖A‖ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr i)]
  exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm A i i) (hr i)

/-- The trace estimate has no Hermiticity requirement on the test matrix. -/
theorem psd_trace_mul_bound (M A : Matrix U U ℂ) (hM : psd M) :
    ‖matrixTrace U (M * A)‖ ≤ (matrixTrace U M).re * ‖A‖ := by
  have h : M.IsHermitian := hM.1
  have htr : M.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  let V := star h.eigenvectorUnitary
  change ‖(M * A).trace‖ ≤ M.trace.re * ‖A‖
  rw [htr, ← trace_conj_unitary V (M * A), map_mul]
  have hd : Unitary.conjStarAlgAut ℂ _ V M =
      Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  rw [hd]
  exact (diagonal_trace_mul_bound _ (psd_eigenvalue_nonneg M hM h)
    (Unitary.conjStarAlgAut ℂ _ V A)).trans_eq (by rw [opNorm_conj_unitary])

end
end IsingStability.Stopped
