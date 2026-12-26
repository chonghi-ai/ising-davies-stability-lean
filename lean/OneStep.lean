import Lemma34
import SwitchUnion
import Lemma36
import StoppedComparison

/-!
# Reassembling the oscillations at one time

Only the larger of the live X coefficient and the decaying Z
coefficient needs to be charged against Q = X + Z. The remaining
costs are a stopped path, removal of perturbations, and creation
of coherences. These are charged separately.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L b : ℕ}

theorem combine_oscillations (O Y : Block (Spin (TorusSite d L)))
    (S C a b v e p q : ℝ)
    (hx : totalX Y ≤ S + p * totalQ O)
    (hc : S ≤ C + v * e * totalZ O)
    (hs : C ≤ a * totalX O + b * totalQ O)
    (hz : totalZ Y ≤ e * totalZ O + q * totalQ O) :
    totalQ Y ≤ (max a ((v+1)*e) + b + (p+q)) * totalQ O := by
  let m := max a ((v+1)*e)
  have hmax : a * totalX O + (v+1)*e * totalZ O ≤ m * totalQ O := by
    rw [totalQ_eq O, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (totalX_nonneg O))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (totalZ_nonneg O))
  rw [totalQ_eq Y]
  change _ ≤ (m + b + (p+q)) * totalQ O
  linarith only [hx, hc, hs, hz, hmax]

variable (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
  (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
  (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload

theorem one_step_box :
    let α := dephasingRate d J h β κ
    let m := reducedRate d H
    let u := uTorus d b (by omega) J h β T
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (max (boxVol d (R-2) * (u + speedTheta d (halfLayer R) T))
           ((boxVol d R+1) * Real.exp (-α*T)) +
        boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T +
        ε * H * (boxVol d R * expBudget m T + dampedBudget α m T)) * totalQ O := by
  intro α m u
  rw [mul_add (ε * H), ← mul_assoc (ε * H)]
  exact combine_oscillations O _ _ _ _ _ _ _ _ _
    (switching_improved (by omega) R J h β κ ε P K hk he he1 hK T hT O H hH hload)
    (discard_ball_coherences_box (by omega) R J h β κ ε P K hJ hβ hk he hK T hT O)
    (reduced_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
      H hH hload (fun _ => ⟨0, by omega⟩)).core
    (dephasing_explicit J h β κ ε P K (by omega) hJ hβ hk he hK H hH hload T hT O he1 Finset.univ)

theorem one_step_profile (o : TorusSite d L) :
    let α := dephasingRate d J h β κ
    let m := reducedRate d H
    let u := uTorus d b (by omega) J h β T
    let v := ((geoBall o R).card : ℝ)
    let C := switchUnion (by omega) R P (perturbWeight P K)
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (max (liveCoeff o R T u) ((v+1) * Real.exp (-α*T)) +
        v * Real.exp (m*T) * speedTerm d (R-1) T +
        (ε * C * expBudget m T + ε * H * dampedBudget α m T)) * totalQ O :=
  combine_oscillations O _ _ _ _ _ _ _ _ _
    (switching_union (by omega) R J h β κ ε P K hk he he1 hK T hT O H hH hload)
    (discard_ball_coherences_sum (by omega) R J h β κ ε P K hJ hβ hk he hK T hT O o)
    (reduced_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
      H hH hload o).radial
    (dephasing_explicit J h β κ ε P K (by omega) hJ hβ hk he hK H hH hload T hT O he1 Finset.univ)

/-- The original single-time inequality of Section 5. -/
theorem one_step_original :
    let α := dephasingRate d J h β κ
    let m := propRate d κ H
    let u := uTorus d b (by omega) J h β T
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (boxVol d R * (u + 2 * speedTheta d (halfLayer R) T) +
        boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T +
        (boxVol d R+1) * Real.exp (-α*T) + ε * H * (boxVol d R+1) * expBudget m T) *
        totalQ O := by
  intro α m u
  have hbound := combine_oscillations O _ _ _ _ _ _ _ _ _
    (switch_off_near_site (by omega) R J h β κ ε P K hk he he1 hK T hT O H hH hload)
    (discard_ball_coherences_box (by omega) R J h β κ ε P K hJ hβ hk he hK T hT O)
    (physical_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
      H hH hload (fun _ => ⟨0, by omega⟩)).original
    (dephasing_original_budget J h β κ ε P K (by omega) hJ hβ hk he hK H hH hload T hT O he1)
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (totalQ_nonneg O))
  have hu : 0 ≤ u := (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
  have hs := (speedTerm_nonneg d (halfLayer R) T hT).trans (speedTerm_le_theta d _ T hT)
  have hv := boxVol_pos d R
  have ha : 0 ≤ boxVol d R * (u + 2 * speedTheta d (halfLayer R) T) := by positivity
  have hz : 0 ≤ (boxVol d R+1) * Real.exp (-α*T) := by positivity
  have hm := max_le (le_add_of_nonneg_right hz) (le_add_of_nonneg_left ha)
  change max (boxVol d R * (u + 2 * speedTheta d (halfLayer R) T))
    ((boxVol d R+1) * Real.exp (-α*T)) + boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T +
    (ε * H * boxVol d R * expBudget m T + ε * H * expBudget m T) ≤ _
  linarith only [hm]

end
end IsingStability.Stopped
