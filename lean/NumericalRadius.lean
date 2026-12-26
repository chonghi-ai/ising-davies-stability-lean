import PureSpectral

/-!
# The Hermitian hypothesis in the variational step

The two by two nilpotent shift has operator norm one and numerical radius
one half. The bound is proved for *all* density matrices, and a single
pure state attains it.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

def nilShift : Block (Fin 2) := Matrix.single 0 1 1

theorem nilShift_not_hermitian : ¬ nilShift.IsHermitian := by
  intro h
  have he := h.apply 0 1
  simp [nilShift] at he

theorem nilShift_norm : ‖nilShift‖ = 1 := by
  have h : ‖nilShift‖ * ‖nilShift‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, nilShift, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul,
      ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_one]
  nlinarith [norm_nonneg nilShift]

theorem nilShift_trace (ρ : Block (Fin 2)) : matrixTrace _ (ρ * nilShift) = ρ 1 0 := by
  simp [matrixTrace_apply, nilShift, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

/-- Test positivity on (r, -z) with z the lower off-diagonal entry
and r its norm. This avoids division by z or either diagonal entry. -/
theorem nilShift_numerical_le (ρ : Block (Fin 2)) (hp : psd ρ) (ht : matrixTrace _ ρ = 1) :
    ‖matrixTrace _ (ρ * nilShift)‖ ≤ 1/2 := by
  rw [nilShift_trace]
  let z := ρ 1 0
  let r := ‖z‖
  have hz : z * star z = (r : ℂ) * r := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq, Complex.ofReal_mul]
  have he : ρ 0 1 = star z := ((show ρ.IsHermitian from hp.1).apply 0 1).symm
  rw [matrixTrace_apply, Fin.sum_univ_two] at ht
  have hq := hp.2 ![(r : ℂ), -z]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal] at hq
  have hx : ((r : ℂ) * ρ 0 0 * r + (r : ℂ) * ρ 0 1 * -z) +
      (-(star z) * ρ 1 0 * r + -(star z) * ρ 1 1 * -z) =
      (r : ℂ) * r * (1 - 2 * r) := by
    rw [he, show ρ 1 0 = z from rfl]
    calc
      _ = (r : ℂ) * r * ρ 0 0 + z * star z * (ρ 1 1 - 2 * r) := by ring
      _ = (r : ℂ) * r * (ρ 0 0 + ρ 1 1 - 2 * r) := by rw [hz]; ring
      _ = _ := by rw [ht]
  change 0 ≤ (((r : ℂ) * ρ 0 0 * r + (r : ℂ) * ρ 0 1 * -z) +
    (-(star z) * ρ 1 0 * r + -(star z) * ρ 1 1 * -z)).re at hq
  rw [hx, show (r : ℂ) * r * (1 - 2 * r) = ((r*r*(1-2*r) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re] at hq
  change r ≤ 1/2
  by_contra! h
  exact (not_lt_of_ge hq) (mul_neg_of_pos_of_neg (by positivity) (by linarith))

theorem nilShift_attained :
    ∃ v : Fin 2 → ℂ, matrixTrace _ (pureBlock v) = 1 ∧
      ‖matrixTrace _ (pureBlock v * nilShift)‖ = 1/2 := by
  let w : ℂ := ⟨1/2,1/2⟩
  have hw : w * star w = ((1/2 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [w, Complex.star_def, Complex.mul_re, Complex.mul_im]
  refine ⟨fun _ => w, ?_, ?_⟩
  · rw [pureBlock_trace, Fin.sum_univ_two, hw]
    norm_num
  · rw [nilShift_trace, pureBlock_apply, hw, Complex.norm_of_nonneg (by norm_num)]

theorem nilShift_maximum :
    IsGreatest {a : ℝ | ∃ ρ : Block (Fin 2), psd ρ ∧ matrixTrace _ ρ = 1 ∧
      ‖matrixTrace _ (ρ * nilShift)‖ = a} (1/2) := by
  obtain ⟨v,ht,he⟩ := nilShift_attained
  refine ⟨⟨pureBlock v,pureBlock_psd v,ht,he⟩, ?_⟩
  rintro _ ⟨ρ,hρ,ht,rfl⟩
  exact nilShift_numerical_le ρ hρ ht

theorem nilShift_gap (ρ : Block (Fin 2)) (hp : psd ρ) (ht : matrixTrace _ ρ = 1) :
    ‖matrixTrace _ (ρ * nilShift)‖ < ‖nilShift‖ := by
  rw [nilShift_norm]
  exact (nilShift_numerical_le ρ hp ht).trans_lt (by norm_num)

end
end IsingStability.Stopped
