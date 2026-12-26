import DephasingDefs
import DephasingComm
import DampedIncrement
import OddSite

/-!
# Infinitesimal decay of the physical Z oscillation

Keep all retained perturbations in the contractive generator M and
remove just the Davies site i. The forcing is exactly the commutator
of the Z conjugation with the full generator. Only the output
difference needs to be odd at i.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

theorem deltaZ_backward_deriv {V : Type} [Fintype V] [DecidableEq V]
    (D : EndBlock (Spin V)) (i : V) (O : Block (Spin V)) (t : ℝ) :
    let Y := EntryFlow.flow D t O
    HasDerivAt (fun r => spinAd i true (EntryFlow.flow D (t-r) O) - EntryFlow.flow D (t-r) O)
      (-(D (spinAd i true Y - Y) + spinDefect D i true Y)) 0 := by
  intro Y
  have hy : HasDerivAt (fun r => EntryFlow.flow D (t-r) O) (-(D Y)) 0 := by
    apply (entryFlow_backward_deriv D Y).congr_of_eventuallyEq
    refine Eventually.of_forall fun r => ?_
    change EntryFlow.flow D (t-r) O = _
    rw [sub_eq_neg_add, EntryFlow.add]
  have hz := (spinAd i true).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
  apply (hz.sub hy).congr_deriv
  change spinAd i true (-(D Y)) - -(D Y) = _
  rw [map_neg, map_sub, spinDefect]
  abel

variable {d L : ℕ}

theorem dephasing_increment (J h β κ ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (i : TorusSite d L) (O : Block (Spin (TorusSite d L)))
    (t : ℝ) (η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), fullZ i Y - fullZ i (EntryFlow.flow D (t-r) O) ≤
      r * ((‖spinDefect D i true Y‖ - dephasingRate d J h β κ * fullZ i Y) + η) := by
  intro D Y
  let M := (∑ k ∈ Finset.univ.erase i, torusSiteGen J h β κ k) +
    ε • ∑ a ∈ s, onSupport (P a) (K a)
  have hM : IsGKLS M :=
    .add (.sum _ _ fun k _ => torusSiteGen_gkls J h β κ hk k)
      (.scale he (.sum _ _ fun a _ => onSupport_gkls (P a) (hK a)))
  have hs : D = observableDual M + observableDual (torusSiteGen J h β κ i) := by
    rw [← dual_add]
    unfold D M familyGen
    rw [add_right_comm _ _ (torusSiteGen J h β κ i), Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  let g (u : ℝ) := spinAd i true (EntryFlow.flow D u O) - EntryFlow.flow D u O
  refine damped_increment M hM (siteDamping J h β i)
    (siteDamping_nonneg J h β hL hJ hb i) (dephasingRate d J h β κ) g t
    (spinDefect D i true Y) ?_ η hη
  apply (deltaZ_backward_deriv D i O t).congr_deriv
  change -(D (spinAd i true Y - Y) + spinDefect D i true Y) = _
  have hsplit (B : Block (Spin (TorusSite d L))) :
      D B = observableDual M B + observableDual (torusSiteGen J h β κ i) B := by
    rw [hs, LinearMap.add_apply]
  rw [hsplit (spinAd i true Y - Y), odd_site_action J h β κ i Y]
  dsimp only [g, Y]
  abel

end
end IsingStability.Stopped
