import TraceNormJordan
import IterateFlow
import StateDefs
import Lemma31

/-!
# Trace-distance mixing at arbitrary times from a single half contraction

Write t = nT + u with 0 ≤ u < T. Evolve the two states for time u first,
then apply duality to the remaining n full steps. The state constraint
is preserved at the residual time, so no propagation estimate enters
the prefactor.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem pair_expectation_bound {V : Type} [Fintype V] [DecidableEq V]
    (ρ σ : Block (Spin V)) (hρ : IsState ρ) (hσ : IsState σ) (A : Block (Spin V)) :
    ‖matrixTrace _ ((ρ - σ) * A)‖ ≤ ∑ k, fullQ k A := by
  let B := A - normalizedSpinTrace A • (1 : Block (Spin V))
  have he : matrixTrace _ ((ρ - σ) * B) = matrixTrace _ ((ρ - σ) * A) := by
    unfold B
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      map_sub, matrixTrace_csmul, map_sub, hρ.2, hσ.2, sub_self, smul_zero, sub_zero]
  have hb : ‖B‖ ≤ (1/2:ℝ) * ∑ k, fullQ k A := pauli_global_bound A
  rw [← he, Matrix.sub_mul, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (psd_trace_mul_bound _ B hρ.1)
    (psd_trace_mul_bound _ B hσ.1)).trans ?_)
  rw [hρ.2, hσ.2, Complex.one_re, one_mul]
  linarith only [hb]

variable {d L : ℕ} (D : EndBlock (Spin (TorusSite d L))) (hD : IsGKLS D)
  (T : ℝ) (hT : 0 < T)
  (half : ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
    totalQ (EntryFlow.flow (observableDual D) T O) ≤ (1/2) * totalQ O)

include hD half in
theorem pair_test_steps (n : ℕ)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ)
    (A : Block (Spin (TorusSite d L))) (hA : A.IsHermitian) :
    ‖matrixTrace _ ((EntryFlow.flow D (n*T) ρ - EntryFlow.flow D (n*T) σ) * A)‖ ≤
      (1/2:ℝ)^n * totalQ A := by
  rw [Matrix.sub_mul, map_sub, trace_flow_dual_real D hD, trace_flow_dual_real D hD,
    ← map_sub, ← Matrix.sub_mul, flowDual_eq_exp D hD]
  exact (pair_expectation_bound ρ σ hρ hσ _).trans
    (iterate_oscillation_steps D hD T half n A hA)

include hD hT half in
theorem pair_test_floor (t : ℝ) (ht : 0 ≤ t)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ)
    (A : Block (Spin (TorusSite d L))) (hA : A.IsHermitian) :
    ‖matrixTrace _ ((EntryFlow.flow D t ρ - EntryFlow.flow D t σ) * A)‖ ≤
      (1/2:ℝ)^⌊t/T⌋₊ * totalQ A := by
  have hu := (step_remainder T hT t ht).1
  have hb := pair_test_steps D hD T half ⌊t/T⌋₊ _ _
    (state_flow D hD _ hu ρ hρ) (state_flow D hD _ hu σ hσ) A hA
  rw [← EntryFlow.add, ← EntryFlow.add, add_sub_cancel] at hb
  exact hb

include hD hT half in
theorem pair_mixing_floor (t : ℝ) (ht : 0 ≤ t)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤
      4 * ((L^d : ℕ) : ℝ) * (1/2:ℝ)^⌊t/T⌋₊ := by
  refine traceNorm_le_hermitian _ ((state_hermitian (state_flow D hD t ht ρ hρ)).sub
    (state_hermitian (state_flow D hD t ht σ hσ))) _ fun A hA ha => ?_
  refine (pair_test_floor D hD T hT half t ht ρ σ hρ hσ A hA).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((fullQ_sum_upper A).trans ?_) (by positivity)
  rw [torusSite_card]
  exact mul_le_of_le_one_right (by positivity) ha

include hD hT half in
theorem pair_mixing (t : ℝ) (ht : 0 ≤ t)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤
      8 * ((L^d : ℕ) : ℝ) * Real.exp (-(Real.log 2 / T)*t) := by
  refine (pair_mixing_floor D hD T hT half t ht ρ σ hρ hσ).trans ?_
  refine (mul_le_mul_of_nonneg_left (half_pow_floor T hT t)
    (by positivity : (0 : ℝ) ≤ 4 * ((L^d : ℕ) : ℝ))).trans_eq ?_
  ring

end
end IsingStability.Stopped
