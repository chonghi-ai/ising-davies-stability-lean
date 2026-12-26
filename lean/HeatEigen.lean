import UpgradeDistance
import ClassicalTV

/-!
# Eigenfunctions of the heat-bath semigroup

A positive decay parameter denotes an eigenvalue of the negative
generator. We first prove the exponential formula and then transfer it
to diagonal observables of the reference quantum dynamics.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem eigen_evolve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : E →L[ℝ] E) (f : E) (r : ℝ)
    (hf : Q f = r • f) (t : ℝ) :
    evolveAt Q t f = Real.exp (r*t) • f := by
  have hp (n : ℕ) : (Q ^ n) f = (r^n) • f := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hf,smul_smul,pow_succ]
  have he := (ContinuousLinearMap.apply ℝ E f).hasSum (EntryFlow.exp_terms Q t)
  have hs := (NormedSpace.expSeries_div_hasSum_exp (r*t)).smul_const f
  rw [Real.exp_eq_exp_ℝ]
  apply he.unique
  refine hs.congr_fun fun n => ?_
  simp only [map_smul, ContinuousLinearMap.apply_apply, hp, smul_smul,mul_pow]
  rw [mul_comm (r^n),mul_div_right_comm]

variable {d L : ℕ} (J h β : ℝ) (r : ℝ) (f : Spin (TorusSite d L) → ℝ)
    (he : heatQ (torusProb J h β) f = (-r) • f)
include he

theorem heat_eigen_evolve (t : ℝ) :
    evolveAt (heatQ (torusProb J h β)) t f = Real.exp (-r*t) • f :=
  eigen_evolve _ _ _ he t

theorem heat_eigen_diagonal (κ t : ℝ) :
    EntryFlow.flow (observableDual (referenceGen d L J h β κ)) t (heatDiag f) =
      Real.exp (-r*t) • heatDiag f := by
  rw [reference_diagonal_flow, heat_eigen_evolve J h β r f he]
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [heatDiag, Complex.real_smul]
  · simp [heatDiag, hxy]

theorem heat_eigen_mean_zero (hl : 3 ≤ L) (hr : 0 < r) :
    (∑ x, gibbsProb J h β x * f x) = 0 := by
  let m := ∑ x, gibbsProb J h β x * f x
  have hi : Real.exp (-r*1) * m = m := by
    calc
      _ = ∑ x, gibbsProb J h β x * evolveAt (heatQ (torusProb J h β)) 1 f x := by
        rw [heat_eigen_evolve J h β r f he]
        simp only [m,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
      _ = m := by
        simp only [classical_kernel_test, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← mul_assoc, ← Finset.sum_mul, classical_gibbs_at J h β hl 1 zero_le_one]
        rfl
  have hn : Real.exp (-r*1) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
  exact (mul_eq_zero.mp (show (Real.exp (-r*1)-1)*m = 0 by rw [sub_mul,hi,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr hn)

end
end IsingStability.Stopped

