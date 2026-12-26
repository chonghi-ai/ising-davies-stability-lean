import TorusDefect
import FlowTestDual

/-!
# Single-site Z covariance for a retained family

A conjugation by Z changes each matrix entry by a fixed sign. The
commutation with the observable generator therefore passes term by
term through the series for its exponential at every real time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem flow_Z_comm {V : Type} [Fintype V] [DecidableEq V] (D : EndBlock (Spin V))
    (i : V) (hc : ∀ O, D (spinAd i true O) = spinAd i true (D O))
    (t : ℝ) (O : Block (Spin V)) :
    EntryFlow.flow D t (spinAd i true O) = spinAd i true (EntryFlow.flow D t O) := by
  have hp (n : ℕ) : (D ^ n) (spinAd i true O) = spinAd i true ((D ^ n) O) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hc]
  ext σ τ
  have hs := EntryFlow.hasSum D t (spinAd i true O) σ τ
  have ho := EntryFlow.hasSum D t O σ τ
  rw [spinAd_Z_apply]
  by_cases he : σ i = τ i
  · rw [ite_eq_left he]
    simp only [hp, spinAd_Z_apply, he, ite_true] at hs
    exact hs.unique ho
  · rw [ite_eq_right he]
    simp only [hp, spinAd_Z_apply, he, ite_false, smul_neg] at hs
    exact hs.unique ho.neg

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hK : ∀ a, IsGKLS (K a)) (i : TorusSite d L)
    (hi : ∀ a ∈ s, ¬ P a i)

include hK hi in
theorem familyGen_Z_comm (O : Block (Spin (TorusSite d L))) :
    observableDual (familyGen J h β κ ε P K s) (spinAd i true O) =
      spinAd i true (observableDual (familyGen J h β κ ε P K s) O) := by
  simp only [familyGen, dual_add, dual_smul, dual_sum, LinearMap.add_apply,
    LinearMap.smul_apply, sum_at, map_add, map_smul, map_sum, torusSite_Z_comm]
  congr 2
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [observableDual_onSupport (P a) (K a) (hK a)]
  exact support_disjoint_comm (P a) _ i (hi a ha) true O

include hK hi in
theorem family_Z_comm (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t (spinAd i true O) =
      spinAd i true (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t O) :=
  flow_Z_comm _ i (familyGen_Z_comm J h β κ ε P K s hK i hi) t O

include hK hi in
theorem family_deltaZ_comm (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    let D := observableDual (familyGen J h β κ ε P K s)
    EntryFlow.flow D t (spinAd i true O - O) =
      spinAd i true (EntryFlow.flow D t O) - EntryFlow.flow D t O := by
  intro D
  rw [← flowLinear_apply, map_sub, flowLinear_apply, flowLinear_apply]
  exact congrArg (· - EntryFlow.flow D t O) (family_Z_comm J h β κ ε P K s hK i hi t O)

end
end IsingStability.Stopped
