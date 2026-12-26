import DephasingTotal
import DampedBudget
import Lemma33

/-!
# Dephasing on the perturbed torus

Part (a) is uniform over all retained families that avoid the given
site. Part (b) holds even for an arbitrary retained family. The two
tagged integrals are actual limits and the forcing term may be
discounted. Only the subsequent use of propagation needs ε ≤ 1.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hL : 3 ≤ L) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (H : ℝ) (hH : 0 ≤ H)
    (hload : WeightBound P (perturbWeight P K) H)
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

/-- At each retained family this records both the integral and its bound. -/
structure DephasingBounds (D : EndBlock (Spin (TorusSite d L))) (α c T : ℝ)
    (O : Block (Spin (TorusSite d L))) : Prop where
  integral : HasTaggedIntegral T (fun t => totalQ (EntryFlow.flow D t O))
    (taggedIntegral T (fun t => totalQ (EntryFlow.flow D t O)))
  weightedIntegral : HasTaggedIntegral T
    (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O))
    (taggedIntegral T (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O)))
  weighted : totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
    c * taggedIntegral T (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O))
  original : totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
    c * taggedIntegral T (fun t => totalQ (EntryFlow.flow D t O))

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_family (s : Finset A) :
    DephasingBounds (observableDual (familyGen J h β κ ε P K s))
      (dephasingRate d J h β κ) (ε * H) T O := by
  let D := observableDual (familyGen J h β κ ε P K s)
  let α := dephasingRate d J h β κ
  have ha : 0 < α := dephasingRate_pos d J h β κ hk
  have hi := continuous_hasTaggedIntegral _ (flow_totalQ_cont O D) T hT
  have hw := continuous_hasTaggedIntegral _ ((decayKernel_cont α T).mul
    (flow_totalQ_cont O D)) T hT
  have hu := dephasing_weighted J h β κ ε P K s hL hJ hβ hk he hK H hload O T hT
  refine ⟨hi, hw, hu, hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hw.mono_real hi hT ?_) (mul_nonneg he hH)))⟩
  intro t ht
  exact mul_le_of_le_one_left (totalQ_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr ht.2)))

/- The two assertions of Lemma 3.4 on the full model. The stand-alone
part (a) is also available without any strength hypothesis. -/
include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_bounds :
    (∀ (s : Finset A) (i : TorusSite d L), (∀ a ∈ s, ¬ P a i) →
      let D := observableDual (familyGen J h β κ ε P K s)
      EntryFlow.flow D T (spinAd i true O - O) =
        spinAd i true (EntryFlow.flow D T O) - EntryFlow.flow D T O ∧
      fullZ i (EntryFlow.flow D T O) ≤
        Real.exp (-(dephasingRate d J h β κ) * T) * fullZ i O) ∧
    DephasingBounds (observableDual (familyGen J h β κ ε P K Finset.univ))
      (dephasingRate d J h β κ) (ε * H) T O := by
  refine ⟨fun s i hi => ?_, dephasing_family J h β κ ε P K hL hJ hβ hk he hK
    H hH hload T hT O Finset.univ⟩
  exact ⟨family_deltaZ_comm J h β κ ε P K s hK i hi T O,
    dephasing_site J h β κ ε P K s hL hJ hβ hk he hK i hi T hT O⟩

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_explicit (he1 : ε ≤ 1) (s : Finset A) :
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) T O) ≤
      Real.exp (-α*T) * totalZ O + ε * H * dampedBudget α (reducedRate d H) T * totalQ O := by
  intro α
  have hx := dephasing_family J h β κ ε P K hL hJ hβ hk he hK H hH hload T hT O s
  have hp := reduced_propagation_bound J h β κ ε P K hk he he1 hK hL H hH hload s
  have hi := dampedBudget_integral α (reducedRate d H) T
    (dephasingRate_pos d J h β κ hk) (reducedRate_pos d H hH) hT (totalQ O)
  rw [mul_assoc (ε * H)]
  exact hx.weighted.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx.weightedIntegral.mono_real hi hT (fun t ht =>
      mul_le_mul_of_nonneg_left (hp.total t ht.1 O) (Real.exp_pos _).le)) (mul_nonneg he hH)))

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_original_budget (he1 : ε ≤ 1) :
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      Real.exp (-α*T) * totalZ O + ε * H * expBudget (propRate d κ H) T * totalQ O := by
  intro α
  have hx := (dephasing_bounds J h β κ ε P K hL hJ hβ hk he hK H hH hload T hT O).2
  have hp := common_propagation_bound J h β κ ε P K hk he he1 hK hL H hH hload Finset.univ
  have hi := expBudget_integral (propRate d κ H) T (propRate_pos d κ H hk hH) hT (totalQ O)
  rw [mul_assoc (ε * H)]
  exact hx.original.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx.integral.mono_real hi hT (fun t ht => hp.total t ht.1 O)) (mul_nonneg he hH)))

end
end IsingStability.Stopped
