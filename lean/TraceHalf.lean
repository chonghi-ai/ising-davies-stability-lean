import TraceContract
import LimitChannel
import IterateFlow

/-!
# Iteration of a trace-distance half contraction

A uniform pairwise bound of one at time T implies a contraction by one half
on the traceless Hermitian subspace. Evolve the two states for the residual
time first. This step never increases their trace distance, even for t < T.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
  (D : EndBlock U) (hD : IsGKLS D) (T : ℝ) (hT : 0 < T)
  (half : ∀ ρ σ, IsState ρ → IsState σ →
    traceNorm (EntryFlow.flow D T ρ - EntryFlow.flow D T σ) ≤ 1)

include hD hT half

theorem trace_half_steps (n : ℕ) (ρ σ : Block U) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D (n*T) ρ - EntryFlow.flow D (n*T) σ) ≤
      (1/2:ℝ)^n * traceNorm (ρ - σ) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, entryFlow_at_zero, pow_zero, one_mul, le_refl]
  | succ n ih =>
    have hρ' := state_flow D hD (n*T) (by positivity) ρ hρ
    have hσ' := state_flow D hD (n*T) (by positivity) σ hσ
    have hb := traceless_pair_bound (flowLinear D T) 1 half _
      ((state_hermitian hρ').sub (state_hermitian hσ'))
      (by rw [map_sub, hρ'.2, hσ'.2, sub_self])
    rw [map_sub, flowLinear_apply, flowLinear_apply] at hb
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, EntryFlow.add, EntryFlow.add,
      pow_succ', mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem trace_half_distance (t : ℝ) (ht : 0 ≤ t)
    (ρ σ : Block U) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤
      (1/2:ℝ)^⌊t/T⌋₊ * traceNorm (ρ - σ) := by
  have hu := (step_remainder T hT t ht).1
  have hb := trace_half_steps D hD T hT half ⌊t/T⌋₊ _ _
    (state_flow D hD _ hu ρ hρ) (state_flow D hD _ hu σ hσ)
  rw [← EntryFlow.add, ← EntryFlow.add, add_sub_cancel] at hb
  have hc := traceNorm_contract (flowLinear D _) (state_flow D hD _ hu) _
    ((state_hermitian hρ).sub (state_hermitian hσ))
  rw [map_sub] at hc
  exact hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem trace_half_floor (t : ℝ) (ht : 0 ≤ t)
    (ρ σ : Block U) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤
      2 * (1/2:ℝ)^⌊t/T⌋₊ := by
  have h := traceNorm_sub_le ρ σ
  rw [traceNorm_state _ hρ, traceNorm_state _ hσ, one_add_one_eq_two] at h
  rw [mul_comm]
  exact (trace_half_distance D hD T hT half t ht ρ σ hρ hσ).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem trace_half_traceless (t : ℝ) (ht : 0 ≤ t)
    (Y : Block U) (hy : Y.IsHermitian) (hty : matrixTrace U Y = 0) :
    traceNorm (EntryFlow.flow D t Y) ≤ (1/2:ℝ)^⌊t/T⌋₊ * traceNorm Y := by
  have h := traceless_pair_bound (flowLinear D t) _ (trace_half_floor D hD T hT half t ht) Y hy hty
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

theorem trace_half_mixing (t : ℝ) (ht : 0 ≤ t)
    (ρ σ : Block U) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤
      4 * Real.exp (-(Real.log 2 / T) * t) := by
  refine (trace_half_floor D hD T hT half t ht ρ σ hρ hσ).trans ?_
  exact (mul_le_mul_of_nonneg_left (half_pow_floor T hT t) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end
end IsingStability.Stopped
