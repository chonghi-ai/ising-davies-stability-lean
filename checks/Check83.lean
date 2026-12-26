import BallPairTransfer
import ClockGridCell
import ClockGridSplit
import ClockGridSeed
import ClockGridPast
import ClockGridSpace
import ClockGridCut
import ClockGridInsert
import ClockGridTower
import ClockGridDraw
import ClockGridThin
import ClockGridSub
import ClockGridFinite
import ClockGridFollow
import ClockGridPath
import ClockGridLimits
import ClockGridRegular
import ClockGridNull
import ClockGridCover
import ClockGridIncrement
import ClockGridExceptional
import SlabGeoDefs
import SlabGeoActive
import SlabGeoField
import SlabGeoDepth
import SlabGeoEmbed
import SlabGeoCompare
import SlabGeoCard
import SlabGeoBox
import SlabGeoBoxHeat
import SlabGeoBoxEnergy
import ThinEscape
import ThinJoint
import ThinOrder
import ThinReflection
import ThinSpin
import SlabPlus
import SlabClock
import SlabGeoBoxLaw
import ThinTimeScale
import SlabDelay
import ThinTimeLeast
import ThinTime
import SlabBounds
import Proposition83
import ClockGridReal
import ClockGridVariation
import ClockGridMarginal
import SlabObstruction
import SlabPoly

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.slabArea
#print IsingStability.Stopped.slabCore
#print IsingStability.Stopped.slabSide
#print IsingStability.Stopped.slabBoxEntry
#print IsingStability.Stopped.slabBoxHamiltonian
#print IsingStability.Stopped.slabBoxBoltzmann
#print IsingStability.Stopped.slabBoxMagnetisation
#print IsingStability.Stopped.boxPlus
#print IsingStability.Stopped.slabMStar
#print IsingStability.Stopped.thinClockMass
#print IsingStability.Stopped.slabRisk
#print IsingStability.Stopped.slabError
#print IsingStability.Stopped.thinTime
#print IsingStability.Stopped.slabDelay
#print IsingStability.Stopped.slabExpProfile
#print IsingStability.Stopped.slabFamily
#print IsingStability.Stopped.ClockGrid.Seed
#print IsingStability.Stopped.ClockGrid.Schedule
#print IsingStability.Stopped.ClockGrid.Cover
#print IsingStability.Stopped.ClockGrid.Null
#print IsingStability.Stopped.ClockGrid.Schedule.path
#print IsingStability.Stopped.ClockGrid.Schedule.localState
#check IsingStability.Stopped.ballPair_cycle_trace
#check IsingStability.Stopped.ballPair_trace
#check IsingStability.Stopped.ballPair_cycle_formula
#check IsingStability.Stopped.ballPair_cycle_v20
#check IsingStability.Stopped.ballPair_singleton_formula
#check IsingStability.Stopped.ClockGrid.below_sum
#check IsingStability.Stopped.ClockGrid.below_step
#check IsingStability.Stopped.ClockGrid.below_hit
#check IsingStability.Stopped.ClockGrid.below_mono
#check IsingStability.Stopped.ClockGrid.below_le
#check IsingStability.Stopped.ClockGrid.below_surj
#check IsingStability.Stopped.ClockGrid.slot_fibre
#check IsingStability.Stopped.ClockGrid.slot_inside
#check IsingStability.Stopped.ClockGrid.Bins.draw_iff
#check IsingStability.Stopped.ClockGrid.Bins.positive
#check IsingStability.Stopped.ClockGrid.Tower.compatible
#check IsingStability.Stopped.ClockGrid.Tower.uniform
#check IsingStability.Stopped.ClockGrid.seen_top
#check IsingStability.Stopped.ClockGrid.seen_le
#check IsingStability.Stopped.ClockGrid.gap_sum
#check IsingStability.Stopped.ClockGrid.top_shot
#check IsingStability.Stopped.ClockGrid.earlier_shot
#check IsingStability.Stopped.ClockGrid.terminal_shot
#check IsingStability.Stopped.ClockGrid.past_clip
#check IsingStability.Stopped.ClockGrid.past_refl
#check IsingStability.Stopped.ClockGrid.liftAt_read
#check IsingStability.Stopped.ClockGrid.dropAt_read
#check IsingStability.Stopped.ClockGrid.merge_assoc
#check IsingStability.Stopped.ClockGrid.insert_before
#check IsingStability.Stopped.ClockGrid.insert_time
#check IsingStability.Stopped.ClockGrid.schedules
#check IsingStability.Stopped.ClockGrid.Schedule.reach
#check IsingStability.Stopped.ClockGrid.Schedule.cofinal
#check IsingStability.Stopped.ClockGrid.Schedule.read_step
#check IsingStability.Stopped.ClockGrid.Schedule.read_eq
#check IsingStability.Stopped.ClockGrid.Schedule.stage_ok
#check IsingStability.Stopped.ClockGrid.Schedule.sample_eq
#check IsingStability.Stopped.ClockGrid.past_lt
#check IsingStability.Stopped.ClockGrid.below_cut
#check IsingStability.Stopped.ClockGrid.contains_cons
#check IsingStability.Stopped.ClockGrid.fixed_end
#check IsingStability.Stopped.ClockGrid.thin
#check IsingStability.Stopped.ClockGrid.Schedule.zero_seen
#check IsingStability.Stopped.ClockGrid.Schedule.all_seen
#check IsingStability.Stopped.ClockGrid.Schedule.atom_pos
#check IsingStability.Stopped.ClockGrid.Schedule.finite
#check IsingStability.Stopped.ClockGrid.Schedule.restrict
#check IsingStability.Stopped.ClockGrid.Follows.refl
#check IsingStability.Stopped.ClockGrid.Follows.trans
#check IsingStability.Stopped.ClockGrid.Follows.ordered
#check IsingStability.Stopped.ClockGrid.step_valid
#check IsingStability.Stopped.ClockGrid.last_follows
#check IsingStability.Stopped.ClockGrid.follows_shot
#check IsingStability.Stopped.ClockGrid.Schedule.follows
#check IsingStability.Stopped.ClockGrid.Schedule.count_mono
#check IsingStability.Stopped.ClockGrid.Schedule.same
#check IsingStability.Stopped.ClockGrid.stamp_mono
#check IsingStability.Stopped.ClockGrid.between_times
#check IsingStability.Stopped.ClockGrid.right_flat
#check IsingStability.Stopped.ClockGrid.left_flat
#check IsingStability.Stopped.ClockGrid.right_spec
#check IsingStability.Stopped.ClockGrid.right_eq
#check IsingStability.Stopped.ClockGrid.right_piece
#check IsingStability.Stopped.ClockGrid.left_piece
#check IsingStability.Stopped.ClockGrid.seq_count
#check IsingStability.Stopped.ClockGrid.null_any
#check IsingStability.Stopped.ClockGrid.cover_outside
#check IsingStability.Stopped.ClockGrid.finite_length
#check IsingStability.Stopped.ClockGrid.Null.avoids
#check IsingStability.Stopped.ClockGrid.Schedule.segment
#check IsingStability.Stopped.ClockGrid.Schedule.increment
#check IsingStability.Stopped.ClockGrid.Schedule.immediate_null
#check IsingStability.Stopped.ClockGrid.Schedule.exceptional_null
#check IsingStability.Stopped.ClockGrid.Schedule.flat_at
#check IsingStability.Stopped.slabArea_mem
#check IsingStability.Stopped.slabCore_mem
#check IsingStability.Stopped.slabCore_zero
#check IsingStability.Stopped.slabCore_coord
#check IsingStability.Stopped.slabCentre_coord
#check IsingStability.Stopped.slabSide_minus
#check IsingStability.Stopped.slabMove_zero
#check IsingStability.Stopped.slabMove_coord
#check IsingStability.Stopped.slabMove_mem
#check IsingStability.Stopped.slabVertical_move
#check IsingStability.Stopped.slabVertical_mem
#check IsingStability.Stopped.slabActive
#check IsingStability.Stopped.slabEntry_eq
#check IsingStability.Stopped.slabVertical_eq
#check IsingStability.Stopped.slabField
#check IsingStability.Stopped.slabProb
#check IsingStability.Stopped.slabProb_flip
#check IsingStability.Stopped.slabNbr_mem
#check IsingStability.Stopped.slabNbr_card
#check IsingStability.Stopped.slabDepth_centre
#check IsingStability.Stopped.slabDepth_step
#check IsingStability.Stopped.slabDepth_margin
#check IsingStability.Stopped.slabMove_inside
#check IsingStability.Stopped.slabProb_local
#check IsingStability.Stopped.slabShift_coord
#check IsingStability.Stopped.slabCore_ext
#check IsingStability.Stopped.slabEmbed_coord
#check IsingStability.Stopped.slabEmbed_centre
#check IsingStability.Stopped.slabEmbed_move
#check IsingStability.Stopped.slabEntry_compare
#check IsingStability.Stopped.slabProb_compare
#check IsingStability.Stopped.slabLayer_mem
#check IsingStability.Stopped.slabLayer_inj
#check IsingStability.Stopped.slabLayer_range
#check IsingStability.Stopped.slabArea_card
#check IsingStability.Stopped.slabBoxEquiv_coord
#check IsingStability.Stopped.slabBoxEquiv_centre
#check IsingStability.Stopped.slabCore_card
#check IsingStability.Stopped.slabBoxMove_inside
#check IsingStability.Stopped.slabEntry_inside
#check IsingStability.Stopped.slabEntry_outside
#check IsingStability.Stopped.slabBoxEntry_eq
#check IsingStability.Stopped.slabBoxField_eq
#check IsingStability.Stopped.slabBoxProb_eq
#check IsingStability.Stopped.slabBox_heatQ
#check IsingStability.Stopped.slabBoxProb_mem
#check IsingStability.Stopped.slabBoxExternal_double
#check IsingStability.Stopped.slabBoxExternal_eq
#check IsingStability.Stopped.slabBoxHamiltonian_eq
#check IsingStability.Stopped.thinNbr_card
#check IsingStability.Stopped.thinDepth_step
#check IsingStability.Stopped.thinEvent_step
#check IsingStability.Stopped.thin_binomial
#check IsingStability.Stopped.thinClock_factorial
#check IsingStability.Stopped.thinClock_means
#check IsingStability.Stopped.thinBins_valid
#check IsingStability.Stopped.thin_word_order
#check IsingStability.Stopped.thin_heat_order
#check IsingStability.Stopped.thinReflect_twice
#check IsingStability.Stopped.thinReflect_update
#check IsingStability.Stopped.thinReflect_heat
#check IsingStability.Stopped.thinReflect_law
#check IsingStability.Stopped.thinReflect_spin
#check IsingStability.Stopped.thinMean_mem
#check IsingStability.Stopped.thinMean_limit
#check IsingStability.Stopped.thinMean_le_top
#check IsingStability.Stopped.thinMean_tv
#check IsingStability.Stopped.slabMag_neg
#check IsingStability.Stopped.boxPlus_mem
#check IsingStability.Stopped.boxPlus_bdd
#check IsingStability.Stopped.slabMStar_le
#check IsingStability.Stopped.slabMStar_le_one
#check IsingStability.Stopped.slabMag_mono
#check IsingStability.Stopped.slabMag_intrinsic
#check IsingStability.Stopped.boxPlus_antitone
#check IsingStability.Stopped.slabMStar_limit
#check IsingStability.Stopped.slabMag_bound
#check IsingStability.Stopped.slab_common_clock
#check IsingStability.Stopped.slab_signal
#check IsingStability.Stopped.slab_classical
#check IsingStability.Stopped.slabBoxBoltzmann_eq
#check IsingStability.Stopped.slabBoxMagnetisation_eq
#check IsingStability.Stopped.slabBoxMagnetisation_tendsto
#check IsingStability.Stopped.thinTime_pos
#check IsingStability.Stopped.thinTime_width
#check IsingStability.Stopped.thin_volume_limit
#check IsingStability.Stopped.thin_no_exp
#check IsingStability.Stopped.thin_exp_three
#check IsingStability.Stopped.slabDelay_longer
#check IsingStability.Stopped.thin_factorial
#check IsingStability.Stopped.slabError_small
#check IsingStability.Stopped.slabError_paper
#check IsingStability.Stopped.thin_least_log
#check IsingStability.Stopped.thin_least
#check IsingStability.Stopped.thin_iterate
#check IsingStability.Stopped.thin_hit_strict
#check IsingStability.Stopped.thin_region_closedHit_le
#check IsingStability.Stopped.thin_region_time
#check IsingStability.Stopped.thin_region_paper
#check IsingStability.Stopped.slab_all_times
#check IsingStability.Stopped.slab_window
#check IsingStability.Stopped.slab_paper
#check IsingStability.Stopped.slab_hit_long
#check IsingStability.Stopped.slab_no_exp
#check IsingStability.Stopped.proposition_83
#check IsingStability.Stopped.slab_odd_width
#check IsingStability.Stopped.ClockGrid.Schedule.path_germ
#check IsingStability.Stopped.ClockGrid.Schedule.path_right
#check IsingStability.Stopped.ClockGrid.Schedule.path_left
#check IsingStability.Stopped.ClockGrid.Schedule.path_match
#check IsingStability.Stopped.ClockGrid.Schedule.path_unique
#check IsingStability.Stopped.ClockGrid.Schedule.path_restrict
#check IsingStability.Stopped.ClockGrid.Schedule.path_order
#check IsingStability.Stopped.ClockGrid.Schedule.path_variation
#check IsingStability.Stopped.ClockGrid.Schedule.regular_sampling
#check IsingStability.Stopped.ClockGrid.at_top
#check IsingStability.Stopped.ClockGrid.Schedule.marginal
#check IsingStability.Stopped.slabMag_nonneg
#check IsingStability.Stopped.slabMStar_nonneg
#check IsingStability.Stopped.slabMStar_eq_zero_of_decay
#check IsingStability.Stopped.slab_linear_eventual
#check IsingStability.Stopped.slab_budget
#check IsingStability.Stopped.slab_no_poly

section
variable {d n N : ℕ} {J β κ t : ℝ} (hN : 2*n+5 ≤ N) (hd : 0 < d)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (hm : 0 < slabMStar d J β)

example : slabMag d J β hN false = -slabMag d J β hN true :=
  slabMag_neg d J β hN

include hJ hb in
example : Antitone (boxPlus d J β) := boxPlus_antitone d J β hJ.le hb

include hJ hb in
example : slabMStar d J β ∈ Set.Icc (0:ℝ) 1 :=
  ⟨slabMStar_nonneg d J β hJ.le hb,slabMStar_le_one d J β⟩

include hJ hb in
example : slabMag d J β hN true = boxPlus d J β n :=
  slabMag_intrinsic d J β hJ.le hb hN

include hd ht in
example : slabRisk d J β hN t ≤ ((↑(2*d):ℝ)*t)^(n+1) / ((n+1).factorial:ℝ) / (↑(2*d):ℝ) :=
  (slab_common_clock d J β hN hd t ht).1

include hd ht in
example : |slabRun d J β hN t false - slabRun d J β hN t true| ≤ 2 * slabRisk d J β hN t :=
  (slab_common_clock d J β hN hd t ht).2

include hd in
example : thinTime d n < slabDelay d n := slabDelay_longer d n hd

include hJ hb hd ht in
example : slabMStar d J β - 2 * slabError d n t ≤ slabRun d J β hN t false :=
  slab_signal d J β hN hd hJ.le hb t ht

include hd hJ hb hk
include hN ht in
example : 2 * slabMStar d J β - 2 * slabError d n t ≤
    2 * frozenWorst J (2*J) β (slabArea d N n) t :=
  (slab_all_times d J β κ hd hJ hb hk hN t ht).2

include hN ht in
example (h : t ≤ slabDelay d n) : 2 * slabMStar d J β - (1/2:ℝ)^n / (↑(2*d) : ℝ) ≤
      regionD J (2*J) β κ (slabArea d N n) t :=
  slab_window d J β κ hd hJ hb hk hN t ht h

example (h : AllRegionDecay (d+1) J (2*J) β κ) : slabMStar d J β = 0 :=
  slabMStar_eq_zero_of_decay d J β κ hd hJ hb hk h

include hm
example (S : ℕ → ℕ) (hS : ∀ n, 1 ≤ n → 2*n+5 ≤ S n) : ¬slabExpProfile d J β κ S :=
  (proposition_83 d J β κ hd hJ hb hk hm).2.1 S hS

include hN in
example (herr : (1/2:ℝ)^n / (↑(2*d) : ℝ) ≤ slabMStar d J β)
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    slabDelay d n / ((⌊Real.log (slabMStar d J β) / Real.log ε⌋₊ + 1 : ℕ):ℝ) <
      closedHit (regionD J (2*J) β κ (slabArea d N n)) ε :=
  (slab_hit_long d J β κ hd hJ hb hk hm hN herr ε he he1).2

example (ε : ℝ) (he : 0 < ε) (hu : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 2*n+5 ≤ N →
      c * ((n:ℝ)+1) < closedHit (regionD J (2*J) β κ (slabArea d N n)) ε :=
  slab_linear_eventual d J β κ hd hJ hb hk hm ε he hu

example : ¬QuantumPoly (slabFamily d) J (2*J) β κ :=
  (slab_no_poly d J β κ hd hJ hb hk hm).1

example : ¬FrozenPoly (slabFamily d) J (2*J) β :=
  (slab_no_poly d J β κ hd hJ hb hk hm).2.1

example : ¬StrictQuantumPoly (slabFamily d) J (2*J) β κ :=
  (slab_no_poly d J β κ hd hJ hb hk hm).2.2
end



section
variable {d n m N M : ℕ} (J β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M) (hn : n ≤ m)
    (i : ↥(slabCore d N n)) (x : Spin ↥(slabCore d N n)) (b : Bool)

include hN in
example : activeSites (slabArea d N n) = slabCore d N n := slabActive d hN

include hN in
example : (slabArea d N n).card = 3*(2*n+3)^d := slabArea_card d hN
include hN in
example : (slabCore d N n).card = (2*n+1)^d := slabCore_card d hN

example : (slabNbr i).card ≤ 2*d := slabNbr_card i
example : slabDepth hN (slabCentre d hN) = 0 := slabDepth_centre d hN
example (j : ↥(slabCore d N n)) (hj : j ∈ slabNbr i) :
    slabDepth hN j ≤ slabDepth hN i + 1 := slabDepth_step hN i j hj

include hN in
example : graphField torusNbr J (2*J) i.val
      (supportPatch (fun k => k ∈ slabCore d N n) (slabSide b) x) =
    J * ∑ j : Fin d, ∑ a : Bool, spinSign (slabEntry b x i j a) := slabField J hN b i x

include hN in
example : frozenProb J (2*J) β (slabCore d N n) (slabSide false) i (fun j => !(x j)) =
    1 - frozenProb J (2*J) β (slabCore d N n) (slabSide true) i x :=
  slabProb_flip J β hN i x

example (hi : slabDepth hN i < n) (z : Spin ↥(slabCore d N n))
    (he : ∀ j ∈ slabNbr i, x j = z j) :
    frozenProb J (2*J) β (slabCore d N n) (slabSide false) i x =
      frozenProb J (2*J) β (slabCore d N n) (slabSide true) i z :=
  slabProb_local J β hN i hi x z he

example : slabEmbed d hM hn (slabCentre d hN) = slabCentre d hM :=
  slabEmbed_centre d hN hM hn

include hN hJ hb in
example (y : Spin ↥(slabCore d M m)) (hxy : ∀ j, y (slabEmbed d hM hn j) ≤ x j) :
    frozenProb J (2*J) β (slabCore d M m) (slabSide true) (slabEmbed d hM hn i) y ≤
      frozenProb J (2*J) β (slabCore d N n) (slabSide true) i x :=
  slabProb_compare J β hJ hb hN hM hn i x y hxy

example : slabBoxEquiv d hN (slabBoxCentre d n) = slabCentre d hN :=
  slabBoxEquiv_centre d hN

example (f : Spin (slabBox d n) → ℝ) :
    heatQ (frozenProb J (2*J) β (slabCore d N n) (slabSide b))
      (fun y => f (y ∘ slabBoxEquiv d hN)) x =
    heatQ (slabBoxProb J β b) f (x ∘ slabBoxEquiv d hN) :=
  slabBox_heatQ J β hN b f x

example : frozenGibbs J (2*J) β (slabCore d N n) (slabSide b) x =
      slabBoxBoltzmann J β b (x ∘ slabBoxEquiv d hN) :=
  slabBoxBoltzmann_eq J β hN b x

example : slabBoxMagnetisation d n J β b = slabMag d J β hN b :=
  slabBoxMagnetisation_eq d J β hN b

include hJ hb in
example : Tendsto (fun k => slabBoxMagnetisation d k J β true) atTop (𝓝 (slabMStar d J β)) :=
  slabBoxMagnetisation_tendsto d J β hJ hb
end


section
variable {d L : ℕ} (n : ℕ) (m ε : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (he : 0 < ε) (he1 : ε < 1) (V : ℕ → ℕ) (D : ℕ → ℝ → ℝ)
    (hv : ∀ r, 1 ≤ r → V r ≤ 3*(2*r+3)^d)
    (hlow : ∀ r, 1 ≤ r → 2*m - (1/2:ℝ)^r ≤ D r (thinTime d r))

example : thinTime d n = (((2*n+1 : ℕ):ℝ)+1)/(32*((d:ℝ)+1)) := thinTime_width _ _

example (C ζ γ : ℝ) (hc : 0 < C) (hz : 0 ≤ ζ) (hg : 0 < γ) :
    Tendsto (fun r => C*(V r:ℝ)^ζ * Real.exp (-γ * thinTime d r)) atTop (𝓝 0) :=
  thin_volume_limit d V hv C ζ γ hc hz hg

example : ¬ ∃ C ζ γ : ℝ, 0 < C ∧ 0 ≤ ζ ∧ 0 < γ ∧ ∀ r, 1 ≤ r → ∀ t : ℝ, 0 ≤ t →
      D r t ≤ C*(V r:ℝ)^ζ * Real.exp (-γ*t) := thin_no_exp d m hm V D hv hlow

example : IsLeast {k : ℕ | 0 < k ∧ ε^k < m} (⌊Real.log m / Real.log ε⌋₊ + 1) :=
  thin_least_log m ε hm hm1 he he1

example : IsLeast {k : ℕ | 0 < k ∧ (1/2:ℝ)^k < 1/4} 3 := by
  refine ⟨⟨by decide,by norm_num⟩,fun i hi => ?_⟩
  by_contra! h
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show i ≤ 2 by omega)
  exact (hi.2.not_ge (by norm_num at hp; exact hp))

variable (J h β κ : ℝ) (A : Finset (TorusSite d L)) (hl : 3 ≤ L)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

example (t : ℝ) : closedHit (regionD J h β κ A) ε ≤ t ↔
    0 ≤ t ∧ regionD J h β κ A t ≤ ε := thin_region_closedHit_le J h β κ A hl hJ hb hk ε he t

example (T : ℝ) (hT : 0 ≤ T) (hu : m ≤ regionD J h β κ A T) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ ε^k < m} k ∧ T / k < closedHit (regionD J h β κ A) ε :=
  thin_region_time J h β κ A hl hJ hb hk m ε T hm he he1 hT hu

example (s : ℕ) (hu : 2*m - (1/2:ℝ)^n ≤ regionD J h β κ A (thinTime s n))
    (herr : (1/2:ℝ)^n ≤ m) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ ε^k < m} k ∧
      (((2*n+1 : ℕ):ℝ)+1)/(32*((s:ℝ)+1)*k) < closedHit (regionD J h β κ A) ε :=
  thin_region_paper J h β κ A hl hJ hb hk s n m hm hu herr ε he he1
end

example (k : ℕ) : ballPairCycle k = Matrix.trace (ballPairMatrix k ^ 4) :=
  ballPair_cycle_trace k

example (R : ℕ) (hR : 2 ≤ R) :
    (ballPairCycle (2^(R-1)) - 2^(4*R)) / 2 =
      2*(2^R)^3 + 5*(2^R)^2 + 8*2^R + 16 := ballPair_cycle_formula R hR

example (R : ℕ) (hR : 2 ≤ R) :
    (ballPairCycle (2^(R-1)) - 2^(4*R)) / 2 =
      4*(2^(3*R-1) + 2^(2*R) + 2^(2*R-2) + 2^(R+1))+16 :=
  ballPair_cycle_v20 R hR

example : (∑ j ∈ Finset.range 5, Nat.choose (Nat.choose 4 j) 2) = 27 :=
  ballPair_singleton_formula


section
open ClockGrid
variable {d R U n : ℕ} {J h β : ℝ} (S : ClockGrid.Schedule d J h β)
    (hd : 0 < d) (q r : ClockGrid.Time) (t : Seed) (x T : ClockPast.Span)

include hd in
example : Nonempty (ClockGrid.Schedule d J h β) := ClockGrid.schedules hd J h β

example (u : S.tower.A n) : ∃ a : ℝ, 0 ≤ a ∧ a + S.tower.wt n u ≤ 1 ∧
    ∀ z : Seed, S.tower.draw n z = u ↔ z.val ∈ Set.Ico a (a + S.tower.wt n u) :=
  S.tower.uniform n u

example : S.tower.down n (S.tower.draw (n+1) t) = S.tower.draw n t :=
  S.tower.compatible n t

include hd in
example (l : List ClockGrid.Time) (hl : ClockGrid.valid (l.map asSpan)) :
    ∃ (m : ℕ) (f : S.tower.A m → (ClockGrid.past d J h β (l.map asSpan)).Atom R),
      pushMass f (S.tower.wt m) = (ClockGrid.past d J h β (l.map asSpan)).mass R ∧
      (∀ u : S.tower.A m, ∃ a : ℝ, 0 ≤ a ∧ a + S.tower.wt m u ≤ 1 ∧
        ∀ z : Seed, S.tower.draw m z = u ↔ z.val ∈ Set.Ico a (a + S.tower.wt m u)) ∧
      ∀ (p : ClockGrid.Time), seen (asSpan p) (l.map asSpan) → ∀ z : Seed,
        S.sample R p z = shot d J h β (l.map asSpan) R (f (S.tower.draw m z)) (asSpan p) :=
  S.finite hd R l hl

example (hr : R ≤ U) : S.sample R q t = clipAtom _ (clockInclude d hr) (S.sample U q t) :=
  S.restrict hr q t

example (hqr : q ≤ r) : Follows (S.sample R q t) (S.sample R r t) :=
  S.follows R t hqr

include hd in
example (hr : q < r) :
    ∃ (m : ℕ) (f : S.tower.A m → ClockRecord (ClockCube d R) (clockBins d J h β)),
      pushMass f (S.tower.wt m) = clockRecordWeight _ (stamp r - stamp q) ∧
      ∀ z, S.count R z r = S.count R z q + (f (S.tower.draw m z)).1 :=
  S.increment hd R q r hr

include hd in
example (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∃ Q, CompatibleCubes d J h β (stamp q) (uInfinity d J h β (stamp q)) Q ∧
      ∀ V : ℕ, ∃ (m : ℕ) (f : S.tower.A m → Shot d J h β V),
        pushMass f (S.tower.wt m) = clockJointMass _ (Q V) ∧
        ∀ z, S.sample V q z = f (S.tower.draw m z) :=
  S.marginal hd hJ hb q

include hd in
example : ClockGrid.Null (fun z => ∃ (V : ℕ) (p : ClockGrid.Time),
    S.path V z (asSpan p) ≠ S.localState V z p) := (S.regular_sampling hd).1

include hd in
example : ∃ z : Seed, 1/4 ≤ z.val ∧ z.val ≤ 1/2 ∧
    ∀ V p, S.path V z (asSpan p) = S.localState V z p :=
  (S.regular_sampling hd).2 _ _ (by norm_num) (by norm_num) (by norm_num)

example : ∃ a, x.val < a ∧ ∀ y : ClockPast.Span, x.val ≤ y.val → y.val < a →
    S.path R t y = S.path R t x := S.path_right R t x

example (hx : 0 < x.val) :
    ∃ (a : ClockGrid.Schedule.Local d J h β R) (l : ℝ), 0 ≤ l ∧ l < x.val ∧
      ∀ y : ClockPast.Span, l < y.val → y.val < x.val → S.path R t y = a :=
  S.path_left R t x hx

example (hr : R ≤ U) : S.path R t x = ClockGrid.Schedule.trim hr (S.path U t x) :=
  S.path_restrict hr t x

example (u : ℕ → ClockPast.Span)
    (hu : ∀ i, i < n → (u i).val ≤ (u (i+1)).val)
    (hm : ∀ i, i < n → S.path R t (u i) ≠ S.path R t (u (i+1)))
    (hb : (u n).val ≤ T.val) : n ≤ (S.path R t T).1.1 :=
  S.path_variation R t T u hu hm hb

example (ht : ¬ S.exceptional t) (p : ClockPast.Span → ClockGrid.Schedule.Local d J h β R)
    (hp : ∀ y : ClockPast.Span, ∃ a, y.val < a ∧ ∀ z : ClockPast.Span,
      y.val ≤ z.val → z.val < a → p z = p y)
    (hm : ∀ v, p (asSpan v) = S.localState R t v) : p = S.path R t :=
  S.path_unique ht R p hp hm
end


