import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith

/-!
# Positive exterior blocks

A block on the common quantum exterior may carry any nonnegative mass.
We use the ordinary complex trace, linear over the reals, and impose
Hermitian symmetry separately from the real quadratic form test.
-/

set_option autoImplicit false

namespace IsingStability.Stopped
noncomputable section

/-- Unnormalised trace on the external matrix space. -/
def matrixTrace (W : Type) [Fintype W] : Matrix W W ℂ →ₗ[ℝ] ℂ where
  toFun M := ∑ i, M i i
  map_add' M N := by simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' r M := by simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]

variable {W : Type} [Fintype W]

theorem matrixTrace_apply (M : Matrix W W ℂ) : matrixTrace W M = ∑ i, M i i := rfl

/-- Positive semidefinite complex matrix, with no trace constraint. -/
def psd (M : Matrix W W ℂ) : Prop :=
  M.conjTranspose = M ∧ ∀ v : W → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * M i j * v j).re

theorem psd_zero : psd (0 : Matrix W W ℂ) := by
  simp [psd]

theorem psd_add {M N : Matrix W W ℂ} (hm : psd M) (hn : psd N) : psd (M + N) := by
  refine ⟨by rw [Matrix.conjTranspose_add, hm.1, hn.1], fun v => ?_⟩
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]
  exact add_nonneg (hm.2 v) (hn.2 v)

theorem psd_smul {r : ℝ} {M : Matrix W W ℂ} (hr : 0 ≤ r) (hm : psd M) :
    psd (r • M) := by
  refine ⟨by rw [Matrix.conjTranspose_smul, star_trivial, hm.1], fun v => ?_⟩
  simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum,
    Complex.smul_re, smul_eq_mul]
  exact mul_nonneg hr (hm.2 v)

theorem psd_diag_nonneg {M : Matrix W W ℂ} (hm : psd M) (i : W) : 0 ≤ (M i i).re := by
  classical
  have h := hm.2 (fun j => if i = j then 1 else 0)
  simpa [apply_ite star, ite_mul, mul_ite] using h

theorem psd_trace_nonneg {M : Matrix W W ℂ} (hm : psd M) :
    0 ≤ (matrixTrace W M).re := by
  rw [matrixTrace_apply, Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => psd_diag_nonneg hm i)

theorem psd_diag_im {M : Matrix W W ℂ} (hm : psd M) (i : W) : (M i i).im = 0 := by
  have h := congrArg (fun N : Matrix W W ℂ => (N i i).im) hm.1
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
  exact neg_eq_self.mp h

theorem psd_trace_im {M : Matrix W W ℂ} (hm : psd M) : (matrixTrace W M).im = 0 := by
  rw [matrixTrace_apply, Complex.im_sum]
  exact Finset.sum_eq_zero (fun i _ => psd_diag_im hm i)

/-- A branch of zero mass contributes the zero matrix, so it never needs normalisation. -/
theorem psd_eq_zero_of_trace_re_zero {M : Matrix W W ℂ} (hm : psd M)
    (ht : (matrixTrace W M).re = 0) : M = 0 := by
  classical
  rw [matrixTrace_apply, Complex.re_sum] at ht
  have hd (i : W) : M i i = 0 := by
    refine Complex.ext ?_ (psd_diag_im hm i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => psd_diag_nonneg hm j)).mp ht i
      (Finset.mem_univ i)
  apply Matrix.ext
  intro i j
  -- Test the two coordinates on a vector with coefficients 1 and −M j i.
  have hv (z : ℂ) := hm.2 (fun k => (if i = k then 1 else 0) + (if j = k then z else 0))
  simp [add_mul, mul_add, apply_ite star, ite_mul, mul_ite, Finset.sum_add_distrib,
    hd] at hv
  have hmij := congrArg (fun N : Matrix W W ℂ => N j i) hm.1
  simp only [Matrix.conjTranspose_apply] at hmij
  have h := hv (-M j i)
  rw [← hmij] at h
  simp only [Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
  apply Complex.normSq_eq_zero.mp
  apply le_antisymm _ (Complex.normSq_nonneg _)
  rw [Complex.normSq_apply]
  linarith only [h]

end
end IsingStability.Stopped
