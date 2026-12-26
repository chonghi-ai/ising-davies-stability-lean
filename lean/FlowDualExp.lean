import FlowTestDual

/-!
# The dual flow is the exponential of the observable generator

Pair the entrywise power series with an arbitrary test matrix. The finite
sums over entries commute with the series, so generator duality transfers
each coefficient and uniqueness of the sum identifies the two flows.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U : Type} [Fintype U] (H : Block U →ₗ[ℝ] Block U)

theorem trace_flow_hasSum (t : ℝ) (M A : Block U) :
    HasSum (fun n : ℕ => (t ^ n / n.factorial : ℝ) • matrixTrace U ((H ^ n) M * A))
      (matrixTrace U (EntryFlow.flow H t M * A)) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, Finset.smul_sum, ← smul_mul_assoc]
  exact hasSum_sum (f := fun i (n : ℕ) =>
    ∑ j, ((t ^ n / n.factorial : ℝ) • (H ^ n) M i j) * A j i) (fun i _ =>
      hasSum_sum (f := fun j (n : ℕ) =>
        ((t ^ n / n.factorial : ℝ) • (H ^ n) M i j) * A j i)
          (fun j _ => (EntryFlow.hasSum H t M i j).mul_right (A j i)))

variable [DecidableEq U]

theorem trace_generator_power_dual (hH : IsGKLS H) (n : ℕ) (M A : Block U) :
    matrixTrace U ((H ^ n) M * A) = matrixTrace U (M * (observableDual H ^ n) A) := by
  induction n generalizing A with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' H, pow_succ (observableDual H), mul_apply_eq_comp, mul_apply_eq_comp,
      observableDual_trace H hH, ih]

/-- All real times are allowed, as the identity uses only the exponential series. -/
theorem flowDual_eq_exp (hH : IsGKLS H) (t : ℝ) (A : Block U) :
    flowDual H t A = EntryFlow.flow (observableDual H) t A := by
  apply flowDual_unique H hH t
  intro M
  have hs := trace_flow_hasSum H t M A
  have ht := trace_flow_hasSum (observableDual H) t A M
  simp only [trace_generator_power_dual H hH] at hs
  simp only [matrixTrace_mul_comm _ M] at ht
  exact hs.unique ht

theorem flowDual_add (hH : IsGKLS H) (s t : ℝ) (A : Block U) :
    flowDual H (s + t) A = flowDual H s (flowDual H t A) := by
  simp only [flowDual_eq_exp H hH, EntryFlow.add]

theorem flowDual_deriv (hH : IsGKLS H) (A : Block U) (i j : U) :
    HasDerivAt (fun t => flowDual H t A i j) (observableDual H A i j) 0 := by
  simp only [flowDual_eq_exp H hH]
  exact EntryFlow.deriv _ _ i j

end
end IsingStability.Stopped
