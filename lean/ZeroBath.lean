import ZeroBathDiamond
import ZeroBathLimit

/-! # Appendix A local cover time and the original numerical budget -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

theorem zeroBath_factor (x : ℝ) (hx : 0 < x) :
    Real.exp (-(2 * Real.log x)/2) = x⁻¹ := by
  rw [show -(2 * Real.log x)/2 = -Real.log x by ring,Real.exp_neg,Real.exp_log hx]

theorem zeroBath_paper_budget :
    Real.exp (-(2 * Real.log 5)) + 2 * Real.exp (-(2 * Real.log 5)/2) = (11/25:ℝ) := by
  rw [zeroBath_factor 5 (by norm_num),Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (by norm_num)]
  norm_num

theorem zeroBath_shorter : 0 < 2 * Real.log 4 ∧ 2 * Real.log 4 < 2 * Real.log 5 :=
  ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)⟩

theorem zeroBath_paper (t : ℝ) (ht : 0 ≤ t)
    (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × Spin (TorusSite d L))) :
    traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) M) ≤ (Real.exp (-t) + 2 * Real.exp (-t/2)) * traceNorm M :=
  (zeroBath_diamond J h i t ht A M).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Real.exp_pos _).le) (traceNorm_nonneg M))

theorem zeroBath_local (A : Type) [Fintype A] [DecidableEq A]
    (M : Block (A × Spin (TorusSite d L))) :
    traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) (2 * Real.log 4) X -
      zeroBathLimit J h i X) M) ≤ (1/2:ℝ) * traceNorm M := by
  apply (zeroBath_diamond J h i _ zeroBath_shorter.1.le A M).trans_eq
  rw [zeroBath_factor 4 (by norm_num)]
  norm_num

theorem zeroBath_at_five (A : Type) [Fintype A] [DecidableEq A]
    (M : Block (A × Spin (TorusSite d L))) :
    traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) (2 * Real.log 5) X -
      zeroBathLimit J h i X) M) ≤ (2/5:ℝ) * traceNorm M := by
  apply (zeroBath_diamond J h i _ (zeroBath_shorter.1.trans zeroBath_shorter.2).le A M).trans_eq
  rw [zeroBath_factor 5 (by norm_num)]
  norm_num

end
end IsingStability.Stopped
