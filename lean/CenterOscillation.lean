import Lemma42

/-!
# Lifting the estimates on paired traces to one operator-norm oscillation

Only a bound on pure states with the centre bit fixed is used. The
uniform core bound counts a site once, even when both path estimates
are available there.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem coreWeight_uniform (d R : ℕ) (T u : ℝ) (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hd : 0 < d) (r : ℕ) :
    coreWeight d R T u r ≤ u + speedTheta d (halfLayer R) T := by
  apply (coreWeight_le_paper d R T u hT hd r).trans
  split
  · exact (add_comm _ _).le
  · have he : halfLayer R ≤ r := by unfold halfLayer; omega
    exact (speedTheta_antitone d T hT he).trans (le_add_of_nonneg_left hu)

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  {d : ℕ} {g : ShellGraph C S E} (G : SpeedGeometry g (2*d))
  (J h β κ : ℝ) (K : EndBlock (Spin E)) (T u : ℝ) (c : C) (O : Block (Basis3 C S E))

theorem liveBudget_uniform (hT : 0 ≤ T) (hu : 0 ≤ u) (hd : 0 < d) :
    liveBudget G T u c O ≤
      (u + speedTheta d (halfLayer g.R) T) * ∑ i : C, xOsc (.inl i) O := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (coreWeight_uniform d _ T u hT hu hd _) (xOsc_nonneg _ _)

/-- The cost in the first field can be supplied by a propagation bound.
The second field is unconditional and uses the global norm of O. -/
structure CenterOscillationBounds : Prop where
  weighted : ∀ B : ℝ, ExitCost g J h β κ K T (pinchBall O) B →
    xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * B
  globalBound :
    xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * (2 * ‖O‖)
  uniform : ∀ B : ℝ, ExitCost g J h β κ K T (pinchBall O) B →
    xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
      (u + speedTheta d (halfLayer g.R) T) * (∑ i : C, xOsc (.inl i) O) +
        speedTheta d (g.R-1) T * B

theorem center_oscillation_bounds (hk : 0 ≤ κ) (hK : IsGKLS K) (hT : 0 ≤ T)
    (hu : 0 ≤ u) (hd : 0 < d) (hO : O.IsHermitian)
    (htrace : ∀ (η : Label C S) (v : Spin E → ℂ), bit (.inl c) η = false →
      matrixTrace _ (pureBlock v) = 1 → CenterTraceBounds G J h β κ K T u c η (pureBlock v)) :
    CenterOscillationBounds G J h β κ K T u c O := by
  have hm := cut_common_max g J h β κ K hk hK T c O hO
  have hw (B : ℝ) (hb : ExitCost g J h β κ K T (pinchBall O) B) :
      xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
        liveBudget G T u c O + speedTerm d (g.R-1) T * B := by
    rw [← flowDual_eq_exp _ (cutGen_gkls g J h β κ K hk hK)]
    exact hm.le_of_pure false _ fun η v hη hv => (htrace η v hη hv).combined O B hb
  refine ⟨hw, hw _ (global_exit_cost g J h β κ K O), ?_⟩
  intro B hb
  exact (hw B hb).trans (add_le_add (liveBudget_uniform G T u c O hT hu hd)
    (mul_le_mul_of_nonneg_right (speedTerm_le_theta _ _ _ hT) hb.1))

end
end IsingStability.Stopped
