import ChartOsc
import FlowDualExp

/-!
# Change of basis for the cut evolution and its trace dual

A simultaneous row and column permutation intertwines every power of
the generator. Its inverse acts on the second argument of the full trace
pairing, so taking the dual commutes with the same change of basis.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} (e : A ≃ B)

theorem relabelBlock_symm_apply (M : Block A) :
    relabelBlock e.symm (relabelBlock e M) = M := by
  ext i j
  simp [relabelBlock_apply]

theorem relabelBlock_apply_symm (O : Block B) :
    relabelBlock e (relabelBlock e.symm O) = O :=
  relabelBlock_symm_apply e.symm O

theorem relabelOp_eval (H : EndBlock A) (O : Block B) :
    relabelOp e H O = relabelBlock e (H (relabelBlock e.symm O)) := rfl

theorem power_relabel (H : EndBlock A) (n : ℕ) (O : Block B) :
    (relabelOp e H ^ n) O = relabelBlock e ((H ^ n) (relabelBlock e.symm O)) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (relabelBlock_apply_symm e O).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, relabelOp_eval,
      relabelBlock_symm_apply]

variable [Fintype A] [Fintype B]

theorem flow_relabel (H : EndBlock A) (t : ℝ) (O : Block B) :
    EntryFlow.flow (relabelOp e H) t O =
      relabelBlock e (EntryFlow.flow H t (relabelBlock e.symm O)) := by
  ext i j
  have hs := EntryFlow.hasSum (relabelOp e H) t O i j
  simp only [power_relabel, relabelBlock_apply] at hs
  exact hs.unique (EntryFlow.hasSum H t (relabelBlock e.symm O) (e.symm i) (e.symm j))

theorem relabelBlock_trace (M : Block A) :
    matrixTrace _ (relabelBlock e M) = matrixTrace _ M := by
  rw [matrixTrace_apply, matrixTrace_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem relabelBlock_pairing (M : Block A) (O : Block B) :
    matrixTrace _ (relabelBlock e M * O) = matrixTrace _ (M * relabelBlock e.symm O) := by
  rw [← relabelBlock_trace e (M * _), relabelBlock_mul, relabelBlock_apply_symm]

variable [DecidableEq A] [DecidableEq B]

theorem observableDual_relabel (H : EndBlock A) (hH : IsGKLS H) :
    observableDual (relabelOp e H) = relabelOp e (observableDual H) := by
  apply LinearMap.ext
  intro O
  apply observableDual_unique _ (hH.relabel e)
  intro M
  rw [relabelOp_eval, relabelBlock_pairing, observableDual_trace H hH,
    relabelBlock_pairing, Equiv.symm_symm, relabelOp_eval]

theorem flowDual_relabel (H : EndBlock A) (hH : IsGKLS H) (t : ℝ) (O : Block B) :
    flowDual (relabelOp e H) t O =
      relabelBlock e (flowDual H t (relabelBlock e.symm O)) := by
  rw [flowDual_eq_exp _ (hH.relabel e), observableDual_relabel e H hH, flow_relabel,
    flowDual_eq_exp H hH]

end
end IsingStability.Stopped
