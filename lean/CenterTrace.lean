import IntegratedTelescope
import SpeedMass

/-!
# Single-centre estimates before the common-state reduction

The core weights use both available estimates at inner sites. No
monotonicity of the first term of the exponential tail is assumed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

def coreWeight (d R : ℕ) (T u : ℝ) (r : ℕ) : ℝ :=
  if r ≤ R/2 then min (speedTerm d r T) (speedTerm d (halfLayer R) T / (↑(2*d):ℝ) + u)
  else speedTerm d r T

theorem coreWeight_le_paper (d R : ℕ) (T u : ℝ) (hT : 0 ≤ T) (hd : 0 < d) (r : ℕ) :
    coreWeight d R T u r ≤
      if r ≤ R/2 then speedTheta d (halfLayer R) T + u else speedTheta d r T := by
  unfold coreWeight
  split
  · have hD : (1:ℝ) ≤ (↑(2*d):ℝ) := by exact_mod_cast (show 1 ≤ 2*d by omega)
    exact (min_le_right _ _).trans (add_le_add
      ((div_le_self (speedTerm_nonneg _ _ T hT) hD).trans (speedTerm_le_theta d _ T hT)) le_rfl)
  · exact speedTerm_le_theta d _ T hT

variable {C S E V : Type} [Fintype C] [Fintype S] [Fintype E] [Fintype V]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  {d : ℕ} {g : ShellGraph C S E} (G : SpeedGeometry g (2*d))
  (J h β κ : ℝ) (K : EndBlock (Spin E)) (T u : ℝ) (c : C)
  (η : Label C S) (ρ : Block (Spin E))

def liveBudget (O : Block (Basis3 C S E)) : ℝ :=
  ∑ i : C, coreWeight d g.R T u (G.dist (.inl c) (.inl i)) * xOsc (.inl i) O

def flipResponse (L : EndBlock (Basis3 C S E)) (T : ℝ) (c : C) (η : Label C S)
    (ρ : Block (Spin E)) (A : Block (Basis3 C S E)) : ℝ :=
  ‖matrixTrace _ ((EntryFlow.flow L T (packBlocks (atom (flipAt (.inl c) η) ρ)) -
    EntryFlow.flow L T (packBlocks (atom η ρ))) * A)‖

theorem flipResponse_eq (L : EndBlock (Basis3 C S E)) (hL : IsGKLS L)
    (A : Block (Basis3 C S E)) :
    flipResponse L T c η ρ A =
      ‖matrixTrace _ (packBlocks (atom η ρ) * deltaX (.inl c) (flowDual L T A))‖ := by
  rw [flipResponse, Matrix.sub_mul, map_sub, trace_flow_dual_real L hL,
    trace_flow_dual_real L hL, ← cqTest_flip_sub]
  rfl

theorem flipResponse_initial (A : Block (Basis3 C S E)) :
    flipResponse (cutGen g J h β κ K) T c η ρ A =
      ‖traceEnd g J h β κ K T (initialBlocks c η ρ) A‖ := by
  rw [traceEnd, initialBlocks_first, initialBlocks_second]
  rfl

variable {ψ : C ⊕ S ↪ V} {s : Finset ℝ}

theorem mass_le_coreWeight
    (hm : SpeedMassBounds G ψ s J h β (commonOp g J h β κ K) T u c (initialBlocks c η ρ))
    (i : C) :
    survivalMu g J h β (commonOp g J h β κ K) T (initialBlocks c η ρ) (.inl i) ≤
      coreWeight d g.R T u (G.dist (.inl c) (.inl i)) := by
  have he := hm.point (.inl i)
  have hf := he.1.trans he.2.1
  unfold coreWeight
  split
  · exact le_min hf (hm.inner i ‹_›).1
  · exact hf

structure CenterTraceBounds : Prop where
  live : ∀ O : Block (Basis3 C S E),
    ‖traceLive g J h β κ K T (initialBlocks c η ρ) (pinchBall O)‖ ≤ liveBudget G T u c O
  exit : ∀ (O : Block (Basis3 C S E)) (B : ℝ), ExitCost g J h β κ K T (pinchBall O) B →
    ‖taggedIntegral T (traceOut g J h β κ K T (initialBlocks c η ρ) (pinchBall O))‖ ≤
      speedTerm d (g.R-1) T * B
  combined : ∀ (O : Block (Basis3 C S E)) (B : ℝ), ExitCost g J h β κ K T (pinchBall O) B →
    flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * B
  globalBound : ∀ O : Block (Basis3 C S E),
    flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * (2 * ‖O‖)

theorem center_trace_bounds (hk : 0 ≤ κ) (hK : IsGKLS K) (hT : 0 ≤ T) (hρ : psd ρ)
    (hm : SpeedMassBounds G ψ s J h β (commonOp g J h β κ K) T u c (initialBlocks c η ρ)) :
    CenterTraceBounds G J h β κ K T u c η ρ := by
  let y := initialBlocks c η ρ
  have hy := initialBlocks_pos c η ρ hρ
  have hl (O : Block (Basis3 C S E)) :
      ‖traceLive g J h β κ K T y (pinchBall O)‖ ≤ liveBudget G T u c O := by
    refine (live_osc_bound g J h β κ K hk hK hT y hy O).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (mass_le_coreWeight G J h β κ K T u c η ρ hm i)
      (xOsc_nonneg _ _)
  have he (O : Block (Basis3 C S E)) (B : ℝ) (hb : ExitCost g J h β κ K T (pinchBall O) B) :
      ‖traceEnd g J h β κ K T y (pinchBall O) - traceLive g J h β κ K T y (pinchBall O)‖ ≤
        speedTerm d (g.R-1) T * B :=
    (integrated_telescope g J h β κ K hk hK hT y hy (pinchBall O) hb).trans
      (mul_le_mul_of_nonneg_right (hm.loss.1.trans hm.loss.2.1) hb.1)
  have hc (O : Block (Basis3 C S E)) (B : ℝ) (hb : ExitCost g J h β κ K T (pinchBall O) B) :
      flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤
        liveBudget G T u c O + speedTerm d (g.R-1) T * B := by
    rw [flipResponse_initial]
    refine le_trans ?_ (add_le_add (hl O) (he O B hb))
    simpa only [add_sub_cancel] using norm_add_le (traceLive g J h β κ K T y (pinchBall O))
      (traceEnd g J h β κ K T y (pinchBall O) - traceLive g J h β κ K T y (pinchBall O))
  refine ⟨hl, ?_, hc, fun O => hc O _ (global_exit_cost g J h β κ K O)⟩
  intro O B hb
  rw [(traceOut_hasIntegral g J h β κ K hk hK hT y (pinchBall O)).integral_eq hT]
  exact he O B hb

end
end IsingStability.Stopped
