import DampedContraction
import DephasingSharp
import OneStepV2
import PinchSharp

open IsingStability.Stopped Filter Topology
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

#print rateFloor
#print dephasingRate
#print siteDamping
#check dephasingRate_pos
#check torus_rate_floor
#check torusSiteGen_odd
#check odd_site_action
#check family_Z_comm
#check family_deltaZ_comm
#check damped_increment
#check psd_damping_step
#print dampedGenerator
#check damped_contraction
#check damped_map_bound
#check dephasing_increment
#check dephasing_load
#check dephasing_site
#check backward_barrier
#check continuousOn_hasTaggedIntegral
#check backward_tagged
#check damped_forcing
#check dephasing_total_increment
#check dephasing_weighted
#check dephasing_family
#check dephasing_bounds
#print DephasingBounds
#print dampedBudget
#check dampedBudget_lt
#check expBudget_lt
#check dephasing_explicit
#check dephasing_original_budget
#check drive_gkls
#check drive_norm
#check drive_weight
#check drive_attains
#check tagged_initial
#check drive_initial_rate
#check dephasing_kernel_sharp
#check dephasing_sharp
#check dephasing_weighted_sharp
#print switchCenters
#print switchUnion
#check mem_switchCenters
#check switchUnion_optimal
#check switchUnion_le_ball
#check switching_union
#check combine_oscillations
#check one_step_original
#check one_step_profile
#check one_step_box
#check one_step_threshold_lt
#check one_step_half_max
#check one_step_half
#check one_step_half_of_budget
#print originalSlope
#check original_radius
#check one_step_half_v2

section Dephasing

variable {d L : ℕ} (hL : 3 ≤ L) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
  (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
  (H : ℝ) (hH : 0 ≤ H) (hb : WeightBound P (perturbWeight P K) H)

example : 0 < dephasingRate d J h β 0 := dephasingRate_pos _ _ _ _ _ le_rfl

example : dephasingRate d J h 0 κ = 2 * κ + 1/2 := by
  norm_num [dephasingRate, rateFloor]

include hL hJ hβ hK hT in
example (i : TorusSite d L) :
    fullZ i (EntryFlow.flow (observableDual (familyGen J h β 0 0 P K ∅)) T O) ≤
      Real.exp (-(rateFloor d J h β)*T) * fullZ i O := by
  simpa only [dephasingRate, mul_zero, zero_add] using
    dephasing_site J h β 0 0 P K ∅ hL hJ hβ le_rfl le_rfl hK i (by simp) T hT O

include hK in
example (s : Finset A) (i : TorusSite d L) (hi : ∀ a ∈ s, ¬ P a i) :
    let D := observableDual (familyGen J h β κ ε P K s)
    EntryFlow.flow D (-T) (spinAd i true O - O) =
      spinAd i true (EntryFlow.flow D (-T) O) - EntryFlow.flow D (-T) O :=
  family_deltaZ_comm J h β κ ε P K s hK i hi (-T) O

include hL hJ hβ hk he hK hT hH hb in
example :
    let D := observableDual (familyGen J h β κ ε P K Finset.univ)
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-(dephasingRate d J h β κ)*T) * totalZ O +
      ε * H * taggedIntegral T (fun t => totalQ (EntryFlow.flow D t O)) :=
  (dephasing_bounds J h β κ ε P K hL hJ hβ hk he hK H hH hb T hT O).2.original

include hL hJ hβ hk hK hT hH hb in
example (s : Finset A) :
    let D := observableDual (familyGen J h β κ 3 P K s)
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
      3 * H * taggedIntegral T (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O)) :=
  (dephasing_family J h β κ 3 P K hL hJ hβ hk (by norm_num) hK H hH hb T hT O s).weighted

include hL hJ hβ hk he hK hT hH hb in
example (s : Finset A) (he1 : ε ≤ 1) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let α := dephasingRate d J h β κ
    let m := reducedRate d H
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
      ε * H * ((Real.exp (m*T) - Real.exp (-α*T))/(m+α)) * totalQ O :=
  dephasing_explicit J h β κ ε P K hL hJ hβ hk he hK H hH hb T hT O he1 s

include hL hJ hβ hk in
example (i : TorusSite d L) (e : 0 < ε) (c : ℝ) (hc : c < 1) :
    ¬ (∀ t : ℝ, 0 ≤ t → ∀ Y : Block (Spin (TorusSite d L)), Y.IsHermitian →
       let D := drivenObservable J h β κ ε i
       totalZ (EntryFlow.flow D t Y) ≤ Real.exp (-(dephasingRate d J h β κ)*t) * totalZ Y +
         c * (ε * 2) * taggedIntegral t (fun s => totalQ (EntryFlow.flow D s Y))) :=
  fun hh => hc.not_ge ((dephasing_sharp J h β κ ε i hL hJ hβ hk e c).mp hh)

example (i : TorusSite d L) :
    Tendsto (fun t => fullZ i (EntryFlow.flow (drivenObservable J h β κ (1/10) i) t (spinZ i)) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (2/5)) := by
  convert drive_initial_rate J h β κ (1/10) i (by norm_num) using 2
  norm_num

include hL hb in
example (i : TorusSite d L) (R : ℕ) :
    switchUnion hL R P (perturbWeight P K) ≤ H * ((geoBall i R).card : ℝ) :=
  switchUnion_le_ball hL R P _ (perturbWeight_nonneg P K) H hb i

include hk in
example (R : ℕ) (hH' : 0 < H) (ht : 0 < T) :
    1 / (4 * H * (boxVol d R + 1) * expBudget (propRate d κ H) T) <
      1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
        dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T)) :=
  one_step_threshold_lt d R κ H _ T hk hH' (dephasingRate_pos _ _ _ _ _ hk) ht

end Dephasing

#check switch_increment
#check switch_count
#check switch_source_load
#check switchCost_torus
#print expBudget
#check switching_by_load
#check switch_off_near_site
#check switching_improved
#check switching_ball
#check spinPinch_mixed
#check spinPinch_X
#check torusPinch_comm
#check torusCut_Z_decay
#check discard_ball_coherences
#check discard_ball_coherences_sum
#check discard_ball_coherences_box
#check spinPinch_extremizer
#check discard_ball_coherences_sharp

section SwitchingAndPinching
variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)]

/- Both versions of Proposition 3.5, with the scalar integral expanded. -/
example (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
    (H : ℝ) (hH : 0 ≤ H) (hb : WeightBound P (perturbWeight P K) H) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * (((2*R+1)^d : ℕ) : ℝ) *
        ((Real.exp (propRate d κ H * T) - 1) / propRate d κ H) * totalQ O :=
  switch_off_near_site hL R J h β κ ε P K hk he he1 hK T hT O H hH hb

example (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
    (H : ℝ) (hH : 0 ≤ H) (hb : WeightBound P (perturbWeight P K) H) (o : TorusSite d L) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * ((geoBall o R).card : ℝ) *
        ((Real.exp (reducedRate d H * T) - 1) / reducedRate d H) * totalQ O :=
  switching_ball hL R J h β κ ε P K hk he he1 hK T hT O H hH hb o

/- Exact coincidence for zero scale, without a weight hypothesis. -/
example (hk : 0 ≤ κ) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (O : Block (Spin (TorusSite d L))) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ 0 P K Finset.univ)) T O) =
      ∑ j, fullX j (torusCutFlow hL R J h β κ 0 P K j T O) := by
  simp only [totalX, torus_cut_evolution hL R J h β κ 0 P K hk le_rfl hK,
    familyGen, zero_smul, add_zero]

/- A support straddling the boundary is dropped in full. -/
example (j x y : TorusSite d L) (hx : x ∈ geoBall j R) (hy : y ∉ geoBall j R) :
    outsideTerms j R (fun (_ : Unit) z => z = x ∨ z = y) = ∅ ∧ x ≠ y := by
  refine ⟨?_, fun e => hy (e ▸ hx)⟩
  ext a
  simp only [mem_outsideTerms, Finset.notMem_empty, iff_false]
  exact fun hkeep => hkeep x hx (Or.inl rfl)

/- Lemma 3.6 requires neither the upper bound on ε nor Hermiticity. -/
example (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) (j : TorusSite d L) :
    torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O) =
      torusPinch j R (torusCutFlow hL R J h β κ ε P K j T O) ∧
    fullX j (torusCutFlow hL R J h β κ ε P K j T O) ≤
      fullX j (torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O)) +
      Real.exp (-(2 * κ + rateFloor d J h β) * T) * ∑ i ∈ geoBall j R, fullZ i O :=
  discard_ball_coherences hL R J h β κ ε P K hJ hβ hk he hK T hT O j

example (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (j : TorusSite d L) (c : ℝ) (hc : c < 1) :
    ¬ (∀ T : ℝ, 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
      fullX j (torusCutFlow hL R J h β κ ε P K j T O) ≤
        fullX j (torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O)) +
        c * Real.exp (-(dephasingRate d J h β κ) * T) * ∑ i ∈ geoBall j R, fullZ i O) := by
  rw [discard_ball_coherences_sharp hL R J h β κ ε P K hJ hβ hk he hK j c]
  exact not_le.mpr hc

/- Use the same ball cardinality for the two errors. -/
example (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
    (H : ℝ) (hH : 0 ≤ H) (hb : WeightBound P (perturbWeight P K) H) (o : TorusSite d L) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      stoppedSum (torusCutFlow hL R J h β κ ε P K) R T O +
      ((geoBall o R).card : ℝ) * Real.exp (-(dephasingRate d J h β κ) * T) * totalZ O +
      ε * H * ((geoBall o R).card : ℝ) * expBudget (reducedRate d H) T * totalQ O :=
  (switching_ball hL R J h β κ ε P K hk he he1 hK T hT O H hH hb o).trans
    (add_le_add (discard_ball_coherences_sum hL R J h β κ ε P K hJ hβ hk he hK T hT O o) le_rfl)

/- A zero initial Z budget eliminates the entire aggregate loss. -/
example (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) (hz : totalZ O = 0) :
    (∑ j, fullX j (torusCutFlow hL R J h β κ 1 P K j T O)) ≤
      stoppedSum (torusCutFlow hL R J h β κ 1 P K) R T O := by
  simpa only [hz, mul_zero, add_zero] using
    discard_ball_coherences_box hL R J h β κ 1 P K hJ hβ hk zero_le_one hK T hT O

end SwitchingAndPinching

example {d L : ℕ} (j : TorusSite d L) :
    torusPinch j 0 (spinY j) = 0 ∧ 0 < fullX j (spinY j) ∧
      (∑ k ∈ geoBall j 0, fullZ k (spinY j)) = fullX j (spinY j) := by
  have hj := (mem_geoBall j j 0).mpr (torusDepth_self j).le
  rw [torusPinch_eq_spinPinch]
  exact ⟨spinPinch_spinY j _ hj, spinPinch_extremizer j _ hj⟩

example {d L : ℕ} (R : ℕ) (j : TorusSite d L) :
    switchCenters R (fun k => k = j) = geoBall j R := by
  ext k
  simp [switchCenters]

example {d L : ℕ} (R : ℕ) (w : Fin 3 → ℝ) (j : TorusSite d L) :
    switchLoad R (fun (_ : Fin 3) _ => False) w j = 0 := by
  simp [switchLoad]

example {U : Type} [Fintype U] [DecidableEq U]
    (M : EndBlock U) (hm : IsGKLS M) (H : Block U) (hH : psd H)
    (t : ℝ) (ht : 0 ≤ t) :
    inducedNorm (flowLinear (dampedGenerator M H) t) ≤ 1 :=
  damped_map_bound M hm H hH t ht
