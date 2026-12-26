import FlowContraction
import ChartFlow

/-!
# The trace dual of a term with spectators

The trace pairing on an amplified space pairs each off-diagonal block
with the opposite one. The dual of a local generator therefore leaves
the same spectator register untouched.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem observableDual_ampGen {V : Type} [Fintype V] [DecidableEq V]
    (A : Type) [Fintype A] [DecidableEq A] (D : EndBlock V) (hD : IsGKLS D) :
    observableDual (ampGen A D) = ampGen A (observableDual D) := by
  apply LinearMap.ext
  intro O
  apply observableDual_unique _ (hD.ampGen A)
  intro M
  rw [matrixTrace_amp_pair, matrixTrace_amp_pair]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact observableDual_trace D hD (ampBlock a b M) (ampBlock b a O)

theorem observableDual_onSupport {V : Type} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (K : EndBlock (Spin {e // P e})) (hK : IsGKLS K) :
    observableDual (onSupport P K) = onSupport P (observableDual K) := by
  rw [onSupport, onSupport, ← ampGen_spin, ← ampGen_spin, observableDual_relabel _
    _ (hK.ampGen _), observableDual_ampGen _ _ hK]

end
end IsingStability.Stopped
