import SwitchEstimate
import CutPropagation

/-!
# Switching off every perturbation meeting the ball

The comparison uses the full evolution in the global spin basis and
the cut evolution in the chart of the chosen centre. It applies to
arbitrary observables, with no lower bound on the radius and no upper
bound on it relative to the torus size.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
  (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)

include hk he hK hT in
theorem switching_by_load (m : ℝ) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) t O) ≤
      Real.exp (m*t) * totalQ O)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ l, switchLoad R P (perturbWeight P K) l ≤ C) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * C * expBudget m T * totalQ O := by
  refine le_trans ?_ (add_le_add le_rfl
    (switchCost_torus R J h β κ ε P K hk he hK T hT O m hm hp C hC hc))
  rw [switchCost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact fullX_change j _ _

include hk he hK hT hH hload in
theorem switching_by_volume (m : ℝ) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) t O) ≤
      Real.exp (m*t) * totalQ O)
    (V : ℝ) (hV : 0 ≤ V) (hv : ∀ k : TorusSite d L, ((geoBall k R).card : ℝ) ≤ V) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * V * expBudget m T * totalQ O := by
  rw [mul_assoc ε H V]
  exact switching_by_load hL R J h β κ ε P K hk he hK T hT O m hm hp
    (H*V) (mul_nonneg hH hV) (fun l =>
      (switchLoad_le R P _ (perturbWeight_nonneg P K) V hv l).trans
        (mul_le_mul_of_nonneg_right (hload l) hV))

include hk he he1 hK hT hH hload in
/-- Proposition 3.5 with the original column bound and box volume. -/
theorem switch_off_near_site :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * boxVol d R * expBudget (propRate d κ H) T * totalQ O :=
  switching_by_volume hL R J h β κ ε P K hk he hK T hT O H hH hload
    _ (propRate_pos d κ H hk hH)
    (fun t ht => (common_propagation_bound J h β κ ε P K hk he he1 hK
      hL H hH hload Finset.univ).total t ht O)
    _ (boxVol_pos d R).le (fun k => geoBall_le_box k R)

include hk he he1 hK hT hH hload in
/-- The box estimate with the reduced rate, independent of κ. -/
theorem switching_improved :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * boxVol d R * expBudget (reducedRate d H) T * totalQ O :=
  switching_by_volume hL R J h β κ ε P K hk he hK T hT O H hH hload
    _ (reducedRate_pos d H hH)
    (fun t ht => (reduced_propagation_bound J h β κ ε P K hk he he1 hK
      hL H hH hload Finset.univ).total t ht O)
    _ (boxVol_pos d R).le (fun k => geoBall_le_box k R)

include hk he he1 hK hT hH hload in
/-- The translation-invariant torus ball volume before applying the box estimate. -/
theorem switching_ball (o : TorusSite d L) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * ((geoBall o R).card : ℝ) * expBudget (reducedRate d H) T * totalQ O :=
  switching_by_volume hL R J h β κ ε P K hk he hK T hT O H hH hload
    _ (reducedRate_pos d H hH)
    (fun t ht => (reduced_propagation_bound J h β κ ε P K hk he he1 hK
      hL H hH hload Finset.univ).total t ht O)
    _ (by positivity) (fun k => by rw [geoBall_card_eq k o])

end
end IsingStability.Stopped
