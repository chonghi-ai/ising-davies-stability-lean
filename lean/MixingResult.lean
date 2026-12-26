import Stationary
import MixingTimeAttained
import Lemma22
import TraceHalf

/-!
# Exponential convergence to a unique stationary state

A uniform bound on pairs implies the original state supremum estimate.
Stationary existence is proved independently by time averaging.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

def ExponentialMixing (D : EndBlock U) (B c : ℝ) : Prop :=
  ∃ σ, StationaryState D σ ∧ (∀ ρ, StationaryState D ρ → ρ = σ) ∧
    ∀ t, 0 ≤ t → mixingDistance (flowLinear D) (replacement σ) t ≤ B * Real.exp (-c*t)

theorem decay_limit (B c : ℝ) (hc : 0 < c) :
    Tendsto (fun t => B * Real.exp (-c*t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -c*t) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (-b / c)] with t ht
    linarith only [(div_le_iff₀ hc).mp ht]
  have he := (Real.tendsto_exp_atBot.comp h).const_mul B
  rw [mul_zero] at he
  exact he

theorem mixing_mono (D : EndBlock U) {B c B' c' : ℝ} (hB : 0 ≤ B) (hB' : B ≤ B')
    (hc : c' ≤ c) (h : ExponentialMixing D B c) : ExponentialMixing D B' c' := by
  obtain ⟨σ,hσ,hu,hb⟩ := h
  refine ⟨σ,hσ,hu,fun t ht => (hb t ht).trans ?_⟩
  exact mul_le_mul hB' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) ht))
    (Real.exp_pos _).le (hB.trans hB')

theorem mixing_limit [Nonempty U] (D : EndBlock U) (hD : IsGKLS D) {B c : ℝ} (hc : 0 < c)
    (h : ExponentialMixing D B c) (σ : Block U) (hσ : StationaryState D σ) :
    Tendsto (mixingDistance (flowLinear D) (replacement σ)) atTop (𝓝 0) := by
  obtain ⟨τ,hτ,hu,hb⟩ := h
  rw [hu σ hσ]
  exact squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    (mixing_bounds _ _ (gkls_semigroup D hD) (gkls_replacement D hD τ hτ) t ht).1)
    ((eventually_ge_atTop (0:ℝ)).mono hb) (decay_limit B c hc)

variable [Nonempty U]

theorem mixing_of_pair (D : EndBlock U) (hD : IsGKLS D) (B c : ℝ) (hc : 0 < c)
    (hb : ∀ t, 0 ≤ t → ∀ ρ σ, IsState ρ → IsState σ →
      traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤ B * Real.exp (-c*t)) :
    ExponentialMixing D B c := by
  obtain ⟨σ,hσ⟩ := stationary_exists D hD
  refine ⟨σ,hσ,?_,?_⟩
  · intro ρ hρ
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (decay_limit B c hc) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have he := hb t ht ρ σ hρ.1 hσ.1
    rw [hρ.2 t ht, hσ.2 t ht] at he
    exact (opNorm_le_traceNorm _ ((state_hermitian hρ.1).sub (state_hermitian hσ.1))).trans he
  · intro t ht
    refine (mixingDistance_le_iff D hD σ hσ _ t ht).mpr ?_
    intro ρ hρ
    have he := hb t ht ρ σ hρ hσ.1
    rwa [hσ.2 t ht] at he

theorem mixing_from_trace_half (D : EndBlock U) (hD : IsGKLS D) (T : ℝ) (hT : 0 < T)
    (half : ∀ ρ σ, IsState ρ → IsState σ →
      traceNorm (EntryFlow.flow D T ρ - EntryFlow.flow D T σ) ≤ 1) :
    ExponentialMixing D 4 (Real.log 2 / T) :=
  mixing_of_pair D hD 4 _ (div_pos (Real.log_pos (by norm_num)) hT)
    (trace_half_mixing D hD T hT half)

theorem mixing_from_Q_half {d L : ℕ} (D : EndBlock (Spin (TorusSite d L))) (hD : IsGKLS D)
    (T : ℝ) (hT : 0 < T)
    (half : ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
      totalQ (EntryFlow.flow (observableDual D) T O) ≤ (1/2) * totalQ O) :
    ExponentialMixing D (8 * ((L^d : ℕ) : ℝ)) (Real.log 2 / T) :=
  mixing_of_pair D hD _ _ (div_pos (Real.log_pos (by norm_num)) hT)
    (pair_mixing D hD T hT half)

end
end IsingStability.Stopped
