import ChartFlow
import TorusOscillation
import BallCounting

/-!
# Cut evolution in a fixed spin basis

The chart pulls global observables back to a centre's three registers.
Pinching retains exactly the matrix entries with matching ball spins.
For the cut dynamics it may be moved to the output, where it can only
decrease the single-site X oscillation.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Chart
variable {C S E V : Type} (e : Vertex C S E ≃ V)

theorem ballChart_symm_inside (σ : Spin V) (i : C ⊕ S) :
    bit i ((ballChart e).symm σ).1 = σ (e (.inl i)) := by
  rw [← ballChart_inside, Equiv.apply_symm_apply]

variable [Fintype C] [Fintype S]

def globalPinch (O : Block (Spin V)) : Block (Spin V) :=
  relabelBlock (ballChart e) (pinchBall (relabelBlock (ballChart e).symm O))

theorem globalPinch_apply (O : Block (Spin V)) (σ τ : Spin V) :
    globalPinch e O σ τ =
      if ∀ i : C ⊕ S, σ (e (.inl i)) = τ (e (.inl i)) then O σ τ else 0 := by
  rw [globalPinch, relabelBlock_apply]
  change blockPinch (relabelBlock (ballChart e).symm O) _ _ = _
  rw [blockPinch_apply, relabelBlock_apply]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro h i
    rw [← ballChart_symm_inside e σ i, ← ballChart_symm_inside e τ i, h]
  · intro h
    apply (splitSpin C S).symm.injective
    funext i
    change bit i _ = bit i _
    rw [ballChart_symm_inside, ballChart_symm_inside, h i]

variable [Fintype E] [Fintype V]
  [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]

def chartEvolution (H : EndBlock (Basis3 C S E)) (t : ℝ) (O : Block (Spin V)) :
    Block (Spin V) :=
  EntryFlow.flow (relabelOp (ballChart e) (observableDual H)) t O

theorem chart_evolved_x (H : EndBlock (Basis3 C S E)) (t : ℝ) (O : Block (Spin V))
    (i : C ⊕ S) :
    fullX (e (.inl i)) (chartEvolution e H t O) =
      xOsc i (EntryFlow.flow (observableDual H) t (relabelBlock (ballChart e).symm O)) := by
  rw [← chart_xOsc e, chartEvolution, flow_relabel, relabelBlock_symm_apply]

theorem chart_evolved_pinched_x (H : EndBlock (Basis3 C S E)) (t : ℝ) (O : Block (Spin V))
    (i : C ⊕ S) :
    fullX (e (.inl i)) (chartEvolution e H t (globalPinch e O)) =
      xOsc i (EntryFlow.flow (observableDual H) t (pinchBall (relabelBlock (ballChart e).symm O))) := by
  rw [chart_evolved_x, globalPinch, relabelBlock_symm_apply]

theorem chart_pinched_le (g : ShellGraph C S E) (J h β κ : ℝ) (B : EndBlock (Spin E))
    (hk : 0 ≤ κ) (hB : IsGKLS B) (t : ℝ) (O : Block (Spin V)) (i : C ⊕ S) :
    xOsc i (EntryFlow.flow (observableDual (cutGen g J h β κ B)) t
      (pinchBall (relabelBlock (ballChart e).symm O))) ≤
    fullQ (e (.inl i)) (chartEvolution e (cutGen g J h β κ B) t O) := by
  have hG := cutGen_gkls g J h β κ B hk hB
  refine le_trans ?_ (fullX_le_fullQ _ _)
  rw [chart_evolved_x, ← flowDual_eq_exp _ hG, ← flowDual_eq_exp _ hG,
    cutDual_pinch g J h β κ B hk hB]
  exact xOsc_pinch_le _ _

end Chart

theorem torus_globalPinch_apply {d L : ℕ} (j : TorusSite d L) (R : ℕ)
    (O : Block (Spin (TorusSite d L))) (σ τ : Spin (TorusSite d L)) :
    globalPinch (depthChart (torusDepth j) R) O σ τ =
      if ∀ k ∈ geoBall j R, σ k = τ k then O σ τ else 0 := by
  rw [globalPinch_apply]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro h k hk
    rw [mem_geoBall] at hk
    by_cases hc : torusDepth j k + 2 ≤ R
    · exact h (.inl ⟨k, hc⟩)
    · exact h (.inr ⟨k, by omega⟩)
  · intro h i
    apply h
    rw [mem_geoBall]
    cases i with
    | inl c => exact (Nat.le_add_right _ 2).trans c.property
    | inr s => exact s.property.2

end
end IsingStability.Stopped
