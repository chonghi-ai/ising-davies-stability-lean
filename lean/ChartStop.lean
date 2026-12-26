import GlobalCut

/-!
# Transfer the one-centre theorem without prescribing a labelling

A common envelope at the output sites controls the cost at every
remaining time. Here the ball is enumerated by the two inner registers.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {C S E V : Type} [Fintype C] [Fintype S] [Fintype E] [Fintype V]
  [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]
  {d : ℕ} (e : Vertex C S E ≃ V) {g : ShellGraph C S E} (G : SpeedGeometry g (2*d))
  (J h β κ : ℝ) (D : EndBlock (Spin E)) (T u : ℝ) (c : C) (O : Block (Spin V))

theorem chart_stop_transfer (hk : 0 ≤ κ) (hD : IsGKLS D)
    (H : CenterOscillationBounds G J h β κ D T u c (relabelBlock (ballChart e).symm O)) :
    let F := chartEvolution e (cutGen g J h β κ D)
    let y := fullX (e (.inl (.inl c))) (F T (globalPinch e O))
    let a := liveBudget G T u c (relabelBlock (ballChart e).symm O)
    y ≤ a + speedTerm d (g.R-1) T * (2 * ‖O‖) ∧
    ∀ B : V → ℝ, (∀ i, 0 ≤ B i) →
      (∀ t ∈ Set.Icc 0 T, ∀ i : C ⊕ S, fullQ (e (.inl i)) (F t O) ≤ B (e (.inl i))) →
      y ≤ a + speedTerm d (g.R-1) T * ∑ i : C ⊕ S, B (e (.inl i)) := by
  dsimp only
  rw [chart_evolved_pinched_x]
  constructor
  · have hG := H.globalBound
    rw [relabelBlock_norm] at hG
    exact hG
  · intro B hB hp
    apply H.weighted
    apply exit_cost_of_propagation g J h β κ D hk hD _ _ (Finset.sum_nonneg fun _ _ => hB _)
    intro t ht
    exact Finset.sum_le_sum fun i _ => (chart_pinched_le e g J h β κ D hk hD t O i).trans
      (hp t ht i)

end
end IsingStability.Stopped
