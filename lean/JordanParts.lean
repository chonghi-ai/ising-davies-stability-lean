import PureSpectral
import Sandwich

/-!
# Jordan decomposition and the trace-norm witness

Take the positive and negative parts in a single eigenbasis.
The sign matrix is a Hermitian contraction attaining the sum of
the two traces. The sign at eigenvalue zero is chosen to be one.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

def jordanDiagonal (V : unitary (Block U)) (r : U → ℝ) : Block U :=
  Unitary.conjStarAlgAut ℂ _ V (Matrix.diagonal (fun i => (r i : ℂ)))

variable (V : unitary (Block U)) (r s : U → ℝ)

open scoped ComplexOrder in
theorem jordanDiagonal_psd (hr : ∀ i, 0 ≤ r i) : psd (jordanDiagonal V r) := by
  have hd : (Matrix.diagonal (fun i => (r i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hr i, rfl⟩)
  rw [jordanDiagonal, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  apply psd_sandwich
  refine ⟨hd.isHermitian, fun w => ?_⟩
  have hq := (Complex.nonneg_iff.mp (hd.dotProduct_mulVec_nonneg w)).1
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, ← mul_assoc] at hq
  exact hq

theorem jordanDiagonal_hermitian : (jordanDiagonal V r).IsHermitian := by
  have hd : star (Matrix.diagonal (fun i => (r i : ℂ))) =
      Matrix.diagonal (fun i => (r i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, jordanDiagonal, ← map_star, hd]

theorem jordanDiagonal_trace :
    matrixTrace U (jordanDiagonal V r) = ((∑ i, r i : ℝ) : ℂ) := by
  change (jordanDiagonal V r).trace = _
  rw [jordanDiagonal, trace_conj_unitary, Matrix.trace_diagonal, Complex.ofReal_sum]

theorem jordanDiagonal_sub :
    jordanDiagonal V r - jordanDiagonal V s = jordanDiagonal V (fun i => r i - s i) := by
  simp only [jordanDiagonal, ← map_sub, Matrix.diagonal_sub, Complex.ofReal_sub]

theorem jordanDiagonal_mul :
    jordanDiagonal V r * jordanDiagonal V s = jordanDiagonal V (fun i => r i * s i) := by
  simp only [jordanDiagonal, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

theorem jordanDiagonal_contraction (hr : ∀ i, |r i| ≤ 1) : ‖jordanDiagonal V r‖ ≤ 1 := by
  rw [jordanDiagonal, opNorm_conj_unitary, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hr i

/-- The positive and negative parts are orthogonal and may both be zero. -/
theorem jordan_parts (Y : Block U) (hy : Y.IsHermitian) :
    ∃ P N A : Block U, psd P ∧ psd N ∧ P * N = 0 ∧ Y = P - N ∧
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧
      ‖matrixTrace U (Y * A)‖ = (matrixTrace U P).re + (matrixTrace U N).re ∧
      (matrixTrace U P).re + (matrixTrace U N).re = ∑ i, |hy.eigenvalues i| := by
  let V := hy.eigenvectorUnitary
  let r := hy.eigenvalues
  let p := fun i => max (r i) 0
  let n := fun i => max (-(r i)) 0
  let a := fun i => if 0 ≤ r i then (1:ℝ) else -1
  have he : Y = jordanDiagonal V r := hy.spectral_theorem
  have hparts (i : U) :
      p i * n i = 0 ∧ p i - n i = r i ∧ p i + n i = |r i| ∧ r i * a i = |r i| := by
    rcases le_total 0 (r i) with h | h
    · simp [p,n,a, abs_of_nonneg h, h]
    · simp only [p, n, a, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      split <;> simp_all
      linarith
  have ht : (matrixTrace U (jordanDiagonal V p)).re +
      (matrixTrace U (jordanDiagonal V n)).re = ∑ i, |r i| := by
    rw [jordanDiagonal_trace, jordanDiagonal_trace, Complex.ofReal_re, Complex.ofReal_re,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hparts i).2.2.1)
  refine ⟨jordanDiagonal V p, jordanDiagonal V n, jordanDiagonal V a,
    jordanDiagonal_psd _ _ (fun _ => le_max_right _ _),
    jordanDiagonal_psd _ _ (fun _ => le_max_right _ _), ?_, ?_,
    jordanDiagonal_hermitian _ _, jordanDiagonal_contraction _ _ ?_, ?_, ht⟩
  · rw [jordanDiagonal_mul, show (fun i => p i * n i) = (fun _ => 0) from
      funext (fun i => (hparts i).1)]
    simp [jordanDiagonal]
  · rw [jordanDiagonal_sub, show (fun i => p i - n i) = r from
      funext (fun i => (hparts i).2.1)]
    exact he
  · intro i
    unfold a
    split <;> norm_num
  · rw [he, jordanDiagonal_mul, show (fun i => r i * a i) = (fun i => |r i|) from
      funext (fun i => (hparts i).2.2.2), jordanDiagonal_trace, ht, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _))]

end
end IsingStability.Stopped
