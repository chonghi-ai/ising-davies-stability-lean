import PositiveTraceNorm
import Lemma44

/-!
# Pure states attaining the norm of a Hermitian matrix

The eigenvector is selected by the modulus of its eigenvalue, so the
negative end of the spectrum and the zero matrix are both covered.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type}

def pureBlock (v : U → ℂ) : Block U := Matrix.vecMulVec v (star v)

theorem pureBlock_apply (v : U → ℂ) (i j : U) :
    pureBlock v i j = v i * star (v j) := rfl

variable [Fintype U]

open scoped ComplexOrder in
theorem pureBlock_psd (v : U → ℂ) : psd (pureBlock v) := by
  have h := Matrix.posSemidef_vecMulVec_self_star v
  refine ⟨h.isHermitian, fun w => ?_⟩
  have hq := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg w)).1
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, ← mul_assoc] at hq
  exact hq

theorem pureBlock_trace (v : U → ℂ) :
    matrixTrace U (pureBlock v) = ∑ i, v i * star (v i) := rfl

theorem pureBlock_idempotent (v : U → ℂ) (ht : matrixTrace U (pureBlock v) = 1) :
    pureBlock v * pureBlock v = pureBlock v := by
  have h : dotProduct v (star v) = 1 := ht
  rw [pureBlock, Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm, h, one_smul]

theorem pureBlock_expectation (v : U → ℂ) (M : Block U) :
    matrixTrace U (pureBlock v * M) = dotProduct (M.mulVec v) (star v) := by
  change (Matrix.vecMulVec v (star v) * M).trace = _
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]

variable [DecidableEq U] (M : Block U) (hm : M.IsHermitian)

theorem pureBlock_eigen_trace (i : U) :
    matrixTrace U (pureBlock (hm.eigenvectorBasis i)) = 1 := by
  change dotProduct (hm.eigenvectorBasis i).ofLp (star (hm.eigenvectorBasis i).ofLp) = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hm.eigenvectorBasis.orthonormal.1 i]
  simp

theorem pureBlock_eigen_expectation (i : U) :
    matrixTrace U (pureBlock (hm.eigenvectorBasis i) * M) = (hm.eigenvalues i : ℂ) := by
  have h : dotProduct (hm.eigenvectorBasis i).ofLp (star (hm.eigenvectorBasis i).ofLp) = 1 :=
    pureBlock_eigen_trace M hm i
  rw [pureBlock_expectation, hm.mulVec_eigenvectorBasis, smul_dotProduct, h,
    Complex.real_smul, mul_one]

theorem hermitian_norm_eigenvalues : ‖M‖ = ‖fun i => (hm.eigenvalues i : ℂ)‖ := by
  have hd : Unitary.conjStarAlgAut ℂ _ (star hm.eigenvectorUnitary) M =
      Matrix.diagonal (fun i => (hm.eigenvalues i : ℂ)) :=
    hm.conjStarAlgAut_star_eigenvectorUnitary
  rw [← opNorm_conj_unitary (star hm.eigenvectorUnitary) M, hd, Matrix.l2_opNorm_diagonal]

include hm in
theorem hermitian_pure_attains [Nonempty U] :
    ∃ v : U → ℂ, matrixTrace U (pureBlock v) = 1 ∧ ‖matrixTrace U (pureBlock v * M)‖ = ‖M‖ := by
  let r := fun i => (hm.eigenvalues i : ℂ)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖r j‖) Finset.univ_nonempty
  refine ⟨hm.eigenvectorBasis i, pureBlock_eigen_trace M hm i, ?_⟩
  rw [pureBlock_eigen_expectation M hm i, hermitian_norm_eigenvalues M hm]
  exact le_antisymm (norm_le_pi_norm r i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ j))

end
end IsingStability.Stopped
