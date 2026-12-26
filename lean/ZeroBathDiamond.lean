import ZeroBathFlow
import ZeroBathAncilla
import Proposition37

/-! # Uniform estimate on arbitrary ancillary matrices -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

theorem zeroBath_convex {V : Type} [Fintype V] [DecidableEq V] (X Y : Block V)
    (C u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : traceNorm X ≤ C) (hy : traceNorm Y ≤ C) :
    traceNorm ((1-u) • X + u • Y) ≤ C := by
  have h1 : 0 ≤ 1-u := sub_nonneg.mpr hu'
  refine (traceNorm_triangle _ (u • Y)).trans ?_
  rw [add_sub_cancel_right,traceNorm_smul,traceNorm_smul,abs_of_nonneg h1,abs_of_nonneg hu]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx h1)
    (mul_le_mul_of_nonneg_left hy hu)).trans_eq (by ring)

theorem zeroBath_amp_error (t : ℝ) (A : Type) (M : Block (A × Spin (TorusSite d L))) :
    let a := Real.exp (-t/2)
    amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X - zeroBathLimit J h i X) M =
      a • (M - ((1-a/2) • amp A (zeroBathPinch J h i) M +
        (a/2) • amp A (zeroBathFlip J h i) M)) := by
  ext x y
  rw [amp_apply,zeroBath_flow_error]
  rfl

theorem zeroBath_diamond (t : ℝ) (ht : 0 ≤ t)
    (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × Spin (TorusSite d L))) :
    traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) M) ≤ 2 * Real.exp (-t/2) * traceNorm M := by
  have he : Real.exp (-t/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := zeroBath_amp_pinched J h i A M
  have hf := (zeroBath_amp_flipped J h i A M).trans_le hp
  have hc := zeroBath_convex _ _ _ (Real.exp (-t/2)/2) (by positivity) (by linarith) hp hf
  rw [zeroBath_amp_error,traceNorm_smul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((traceNorm_sub_le _ _).trans (add_le_add le_rfl hc))
    (Real.exp_pos _).le).trans_eq ?_
  ring

end
end IsingStability.Stopped
