import CommonExterior

/-!
# Lemma 4.2. Attained equality for a common exterior state

The observable evolution is the trace dual of the actual cut flow.
Commutation and preservation of adjoints are both derived here from
the underlying physical maps. No conditional-state hypothesis appears.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
  (hk : 0 ≤ κ) (hK : IsGKLS K) (T : ℝ) (c : C)
  (O : Block (Basis3 C S E)) (hO : O.IsHermitian)

include hk hK in
theorem cutDual_pinched :
    blockPinch (flowDual (cutGen g J h β κ K) T (pinchBall O)) =
      flowDual (cutGen g J h β κ K) T (pinchBall O) := by
  rw [cutDual_pinch g J h β κ K hk hK]
  exact blockPinch_twice _

include hk hK hO in
theorem cut_common_max :
    CommonExteriorMax (cutGen g J h β κ K) T c (pinchBall O) :=
  common_exterior_max _ _ _ _ (cutGen_gkls g J h β κ K hk hK)
    (cutDual_pinched g J h β κ K hk hK T O)
    (flowDual_hermitian _ (cutGen_gkls g J h β κ K hk hK) T _ (blockPinch_hermitian hO))

include hk hK hO in
/-- The equality in Lemma 4.2, with the observable exponential on the
left and the two state exponentials in flipResponse on the right. -/
theorem reduce_to_common_exterior :
    let L := cutGen g J h β κ K
    let A := pinchBall O
    xOsc (.inl c) (EntryFlow.flow (observableDual L) T A) =
      sSup {r : ℝ | ∃ (η : Label C S) (ρ : Block (Spin E)), psd ρ ∧
        matrixTrace _ ρ = 1 ∧ flipResponse L T c η ρ A = r} := by
  intro L A
  rw [← flowDual_eq_exp L (cutGen_gkls g J h β κ K hk hK)]
  exact (cut_common_max g J h β κ K hk hK T c O hO).allStates.csSup_eq.symm

include hk hK hO in
theorem reduce_to_pure_exterior (b : Bool) :
    let L := cutGen g J h β κ K
    let A := pinchBall O
    IsGreatest (pureValuesAt L T c A b) (xOsc (.inl c) (EntryFlow.flow (observableDual L) T A)) := by
  intro L A
  rw [← flowDual_eq_exp L (cutGen_gkls g J h β κ K hk hK)]
  exact (cut_common_max g J h β κ K hk hK T c O hO).pureAt b

end
end IsingStability.Stopped
