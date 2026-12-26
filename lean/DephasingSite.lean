import DampedBarrier
import DephasingIncrement

/-!
# Lemma 3.4(a)

On an untouched site the commutator is zero. Its Z oscillation
decays without a weight bound and for arbitrary ε ≥ 0.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ}

theorem dephasing_site (J h β κ ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)] (s : Finset A)
    (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (i : TorusSite d L) (hi : ∀ a ∈ s, ¬ P a i)
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) :
    fullZ i (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) T O) ≤
      Real.exp (-(dephasingRate d J h β κ) * T) * fullZ i O := by
  let D := observableDual (familyGen J h β κ ε P K s)
  have hc (Y) : spinDefect D i true Y = 0 :=
    sub_eq_zero.mpr (familyGen_Z_comm J h β κ ε P K s hK i hi Y).symm
  have hu := damped_decay (dephasingRate d J h β κ) T hT
    (fun t => fullZ i (EntryFlow.flow D t O)) (flow_fullZ_cont O D i) (by
      intro t _ _ η hη
      have hs := dephasing_increment J h β κ ε P K s hL hJ hb hk he hK i O t η hη
      dsimp only at hs
      rw [hc, norm_zero] at hs
      exact hs)
  rwa [entryFlow_at_zero] at hu

end
end IsingStability.Stopped
