import Lemma42
import TorusTrace

/-!
# Attainment for the physical torus, with the actual local cut

No comparison torus is needed for Lemma 4.2 itself. Terms retained
in the cut come from the supports of the original list of generators.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem torus_reduce_to_common_exterior {d L : ℕ} (hL : 3 ≤ L)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (J h β κ ε : ℝ)
    {I : Type} [Fintype I] (P : I → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) (T : ℝ)
    (O : Block (Basis3 (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
      (ExteriorAt (torusDepth j) R))) (hO : O.IsHermitian) :
    let g := torusShell d L hL j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let H := cutGen g J h β κ B
    let c := centerCore j R hr
    CommonExteriorMax H T c (pinchBall O) := by
  intro g B H c
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  exact cut_common_max g J h β κ B hk hB T c O hO

end
end IsingStability.Stopped
