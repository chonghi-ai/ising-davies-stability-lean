import ExitApplications
import FlowDualExp

/-!
# Integrating the stopped contribution

The parameter B bounds the cost at any possible exit time. The global
choice below needs no propagation theorem. The local choice can later
use a single matrix independent of the deleted interaction subfamily.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
  (hk : 0 ≤ κ) (hK : IsGKLS K) {T : ℝ} (hT : 0 ≤ T)
  (y : Survivors C S E) (hy : ∀ i, psd (y i)) (O : Block (Basis3 C S E))

def ExitCost (T : ℝ) (A : Block (Basis3 C S E)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ s ∈ Set.Icc 0 T, min (remainingOsc g J h β κ K T A s) (2 * ‖A‖) ≤ B

theorem global_exit_cost : ExitCost g J h β κ K T (pinchBall O) (2 * ‖O‖) :=
  ⟨by positivity, fun _ _ => (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (pack_read_norm_le O) (by norm_num))⟩

include hk hK in
theorem exit_cost_of_propagation (B : ℝ) (hb : 0 ≤ B)
    (hp : ∀ t ∈ Set.Icc 0 T,
      (∑ i, xOsc i (EntryFlow.flow (observableDual (cutGen g J h β κ K)) t (pinchBall O))) ≤ B) :
    ExitCost g J h β κ K T (pinchBall O) B := by
  refine ⟨hb, fun s hs => (min_le_left _ _).trans ?_⟩
  simp only [remainingOsc, flowDual_eq_exp _ (cutGen_gkls g J h β κ K hk hK)]
  exact hp _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

include hk hK hT in
theorem fluxAt_hasIntegral :
    HasTaggedIntegral T (fluxAt g J h β κ K y) (taggedIntegral T (fluxAt g J h β κ K y)) := by
  have hf := exit_mass_hasIntegral (pBall g J h β) (fun i => writeSpin i.val)
    (commonD g J h β κ K) (common_trace g J h β κ K hk hK) y hT
  exact (hf.integral_eq hT).symm ▸ hf

include hk hK hT hy in
theorem integrated_telescope {B : ℝ} (hb : ExitCost g J h β κ K T O B) :
    ‖traceEnd g J h β κ K T y O - traceLive g J h β κ K T y O‖ ≤
      (taggedIntegral T (fluxAt g J h β κ K y)).re * B := by
  refine integral_norm_flux hT (traceOut_hasIntegral g J h β κ K hk hK hT y O)
    (fluxAt_hasIntegral g J h β κ K hk hK hT y) B ?_
  intro s hs
  exact (traceOut_min_bound g J h β κ K hk hK y hy O s hs).trans
    (mul_le_mul_of_nonneg_left (hb.2 s hs) (fluxAt_nonneg g J h β κ K hk hK y hy hs.1))

include hk hK hT hy in
theorem live_osc_bound :
    ‖traceLive g J h β κ K T y (pinchBall O)‖ ≤
      ∑ i : C, discrepancyMass (.inl i) (blockFlow (survivorGen g J h β κ K) T y) *
        xOsc (.inl i) O := by
  have ht := survivor_pinch_bound _ (survivorFlow_pos g J h β κ K hk hK hT y hy) O
  rw [marginalGap_eq] at ht
  exact ht

end
end IsingStability.Stopped
