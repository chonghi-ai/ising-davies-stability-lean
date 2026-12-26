import FullPinch
import TorusGibbs
import DiagonalStrict
import ScalarFlow

/-!
# Fixed-volume convergence of the unperturbed Davies flow

The diagonal step uses a maximum principle and compactness. No theorem
about convergence of finite Markov chains is assumed. The limiting state
is identified by detailed balance for the specified torus energy.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

abbrev referenceGen (d L : ℕ) (J h β κ : ℝ) : EndBlock (Spin (TorusSite d L)) :=
  ∑ i : TorusSite d L, torusSiteGen J h β κ i

include hl hJ hβ hk

theorem reference_pair (a : ℝ) (ha : 0 < a) :
    ∃ T : ℝ, 0 < T ∧ ∀ ρ σ, IsState ρ → IsState σ →
      traceNorm (EntryFlow.flow (referenceGen d L J h β κ) T ρ -
        EntryFlow.flow (referenceGen d L J h β κ) T σ) ≤ a := by
  have hg := zero_gen_gkls (d := d) (L := L) J h β κ hk
  refine diagonal_to_pair _ hg (zero_flow_diag J h β κ hk 1) ?_
    (full_pinch_approx hl J h β κ hJ hβ hk) a ha
  exact fun A ha' he hd => diagonal_strict J h β κ hk A ha' _ rfl
    (observable_flow_hermitian _ hg 1 A he) (zero_flow_diag J h β κ hk 1 A hd)

theorem reference_quarter :
    ∃ T : ℝ, 0 < T ∧ ∀ Y : Block (Spin (TorusSite d L)),
      Y.IsHermitian → matrixTrace _ Y = 0 →
        traceNorm (EntryFlow.flow (referenceGen d L J h β κ) T Y) ≤ (1/4) * traceNorm Y := by
  obtain ⟨T,hT,hb⟩ := reference_pair (d := d) hl J h β κ hJ hβ hk (1/2) (by norm_num)
  refine ⟨T,hT,fun Y hy ht => ?_⟩
  have hq := traceless_pair_bound (flowLinear (referenceGen d L J h β κ) T)
    (1/2) hb Y hy ht
  rw [flowLinear_apply, show (1/2:ℝ)/2 = 1/4 by norm_num] at hq
  exact hq

theorem gibbs_convergence :
    let D := referenceGen d L J h β κ
    let σ := torusGibbs d L J h β
    StationaryState D σ ∧ (∀ ρ, StationaryState D ρ → ρ = σ) ∧
      Tendsto (mixingDistance (flowLinear D) (replacement σ)) atTop (𝓝 0) := by
  intro D σ
  have hD : IsGKLS D := zero_gen_gkls J h β κ hk
  have hσ : StationaryState D σ := gibbs_stationary hl J h β κ hk
  obtain ⟨T,hT,hb⟩ := reference_pair (d := d) hl J h β κ hJ hβ hk 1 zero_lt_one
  have hm := mixing_from_trace_half D hD T hT hb
  refine ⟨hσ,?_,mixing_limit D hD (div_pos (Real.log_pos (by norm_num)) hT) hm σ hσ⟩
  obtain ⟨τ,_,hu,_⟩ := hm
  exact fun ρ hρ => (hu ρ hρ).trans (hu σ hσ).symm

end
end IsingStability.Stopped
