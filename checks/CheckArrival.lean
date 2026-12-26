import ArrivalRate
import ArrivalGrowth
import ArrivalTag
import Cone25Chain
import Cone25Bound
import Cone25Full
import Cone25World
import Cone25Update
import MarkCountLabel
import MarkCountProfile
import MarkCountBoxes
import MarkCountTotal
import MarkCountUnion
import SuscForm
import SuscRay
import SuscOp
import SuscBlock
import SuscStatic
import SuscGrid
import ArrivalTime
import ArrivalCell
import ArrivalSegment
import ArrivalOrder
import Cone25Spin
import Cone25Limit
import Cone25Ring
import Cone25Joint
import MarkCountCut
import MarkCountDisjoint
import MarkCountLaw
import SuscCorr
import SuscCritical
import SuscGriffiths
import SuscCov
import SuscIncrease
import ArrivalPoint
import ArrivalPoisson
import ArrivalStream
import ArrivalSame
import ArrivalObservation
import ArrivalLaw
import ArrivalHarris
import ArrivalUnions
import ArrivalLimit

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.ClockGrid.Schedule.arrival
#print IsingStability.Stopped.ClockGrid.Schedule.chosenCell
#print IsingStability.Stopped.ClockGrid.Schedule.markAt
#print IsingStability.Stopped.ClockGrid.Schedule.points
#print IsingStability.Stopped.ClockGrid.Schedule.RegularPoints
#print IsingStability.Stopped.ClockGrid.Schedule.ReadsPoints
#print IsingStability.Stopped.ClockGrid.Schedule.ReadsHeat
#print IsingStability.Stopped.ClockGrid.Schedule.cylinder
#print IsingStability.Stopped.ClockGrid.Schedule.strips
#print IsingStability.Stopped.ClockGrid.Observation.generators
#print IsingStability.Stopped.ClockGrid.FiniteCones
#print IsingStability.Stopped.ClockGrid.markArea
#print IsingStability.Stopped.ClockGrid.markPoisson
#print IsingStability.Stopped.Susc.StaticInput
#print IsingStability.Stopped.Susc.Dominates
#print IsingStability.Stopped.Susc.Ordered
#print IsingStability.Stopped.Susc.BlockDiverges
#check IsingStability.Stopped.ClockGrid.Schedule.size_add
#check IsingStability.Stopped.ClockGrid.Schedule.size_mono
#check IsingStability.Stopped.ClockGrid.Schedule.single_total
#check IsingStability.Stopped.ClockGrid.Schedule.two_bound
#check IsingStability.Stopped.ClockGrid.Schedule.skipped_half
#check IsingStability.Stopped.ClockGrid.Schedule.skipped_null
#check IsingStability.Stopped.ClockGrid.Schedule.ordinary_ae
#check IsingStability.Stopped.ClockGrid.Schedule.quiet_lt
#check IsingStability.Stopped.ClockGrid.Schedule.grows
#check IsingStability.Stopped.ClockGrid.Schedule.recurrent_ae
#check IsingStability.Stopped.ClockGrid.tag_site
#check IsingStability.Stopped.ClockGrid.tag_exists
#check IsingStability.Stopped.ClockGrid.tag_unique
#check IsingStability.Stopped.ClockGrid.retained_tag
#check IsingStability.Stopped.ClockGrid.ancestor_snoc
#check IsingStability.Stopped.ClockGrid.ancestor_self
#check IsingStability.Stopped.ClockGrid.ancestor_prefix
#check IsingStability.Stopped.ClockGrid.escapes_snoc
#check IsingStability.Stopped.ClockGrid.escapes_of_influence
#check IsingStability.Stopped.ClockGrid.chainMean
#check IsingStability.Stopped.ClockGrid.breaks_bound
#check IsingStability.Stopped.ClockGrid.outside_of_reach
#check IsingStability.Stopped.ClockGrid.outside_prefix
#check IsingStability.Stopped.ClockGrid.CoherentPath.outside_mono
#check IsingStability.Stopped.ClockGrid.outside_bound
#check IsingStability.Stopped.ClockGrid.HeatLaw.outside_risk
#check IsingStability.Stopped.ClockGrid.HeatLaw.eventually_inside
#check IsingStability.Stopped.ClockGrid.CoherentPath.determines
#check IsingStability.Stopped.ClockGrid.HeatLaw.finite_cones
#check IsingStability.Stopped.ClockGrid.HeatLaw.uniform_prediction_cost
#check IsingStability.Stopped.ClockGrid.FiniteCones.same_clock
#check IsingStability.Stopped.ClockGrid.innerSite_lattice
#check IsingStability.Stopped.ClockGrid.innerSite_depth
#check IsingStability.Stopped.ClockGrid.latticeSite_centre
#check IsingStability.Stopped.ClockGrid.latticeProb_site
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_site
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_centre
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_event
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_joint
#check IsingStability.Stopped.ClockGrid.Schedule.no_ring
#check IsingStability.Stopped.ClockGrid.Schedule.one_ring_bin
#check IsingStability.Stopped.ClockGrid.Schedule.actual_entry
#check IsingStability.Stopped.ClockGrid.Schedule.one_ring
#check IsingStability.Stopped.ClockGrid.markArea_nonneg
#check IsingStability.Stopped.ClockGrid.markArea_value
#check IsingStability.Stopped.ClockGrid.labelWord_box
#check IsingStability.Stopped.ClockGrid.count_profile
#check IsingStability.Stopped.ClockGrid.labelArea_sum
#check IsingStability.Stopped.ClockGrid.tsum_counts
#check IsingStability.Stopped.ClockGrid.poisson_mass_sum
#check IsingStability.Stopped.ClockGrid.power_by_profile
#check IsingStability.Stopped.ClockGrid.mark_multinomial
#check IsingStability.Stopped.ClockGrid.mark_factor
#check IsingStability.Stopped.ClockGrid.list_as_fn
#check IsingStability.Stopped.ClockGrid.Schedule.label_order
#check IsingStability.Stopped.ClockGrid.label_profiles
#check IsingStability.Stopped.ClockGrid.Schedule.label_poisson
#check IsingStability.Stopped.ClockGrid.choose_some
#check IsingStability.Stopped.ClockGrid.choose_none
#check IsingStability.Stopped.ClockGrid.choose_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.marked_poisson
#check IsingStability.Stopped.ClockGrid.alloc_surj
#check IsingStability.Stopped.ClockGrid.poisson_fibre
#check IsingStability.Stopped.ClockGrid.poisson_superposition
#check IsingStability.Stopped.ClockGrid.Schedule.unions_poisson
#check IsingStability.Stopped.Susc.edge_pos
#check IsingStability.Stopped.Susc.energy_nonneg
#check IsingStability.Stopped.Susc.energy_const
#check IsingStability.Stopped.Susc.edge_flip
#check IsingStability.Stopped.Susc.energy_eq
#check IsingStability.Stopped.Susc.basis_dot
#check IsingStability.Stopped.Susc.rayleigh
#check IsingStability.Stopped.Susc.embed_dot
#check IsingStability.Stopped.Susc.onto
#check IsingStability.Stopped.Susc.matrix_action
#check IsingStability.Stopped.Susc.quadratic
#check IsingStability.Stopped.Susc.low_mode
#check IsingStability.Stopped.Susc.poincare
#check IsingStability.Stopped.Susc.invert_sign
#check IsingStability.Stopped.Susc.invert_mag
#check IsingStability.Stopped.Susc.invert_gibbs
#check IsingStability.Stopped.Susc.magnet_mean
#check IsingStability.Stopped.Susc.jump
#check IsingStability.Stopped.Susc.volume_card
#check IsingStability.Stopped.Susc.volume_pos
#check IsingStability.Stopped.Susc.moment_pos
#check IsingStability.Stopped.Susc.chi_pos
#check IsingStability.Stopped.Susc.slack_nonneg
#check IsingStability.Stopped.Susc.edge_tilt
#check IsingStability.Stopped.Susc.energy_magnet
#check IsingStability.Stopped.Susc.adjusted_bound
#check IsingStability.Stopped.Susc.product_bound
#check IsingStability.Stopped.Susc.gap_bound
#check IsingStability.Stopped.Susc.second_eq
#check IsingStability.Stopped.Susc.square_le
#check IsingStability.Stopped.Susc.partial_mean
#check IsingStability.Stopped.Susc.partial_jump
#check IsingStability.Stopped.Susc.flip_mass
#check IsingStability.Stopped.Susc.block_bound
#check IsingStability.Stopped.Susc.chi_blocks
#check IsingStability.Stopped.Susc.abs_gap
#check IsingStability.Stopped.Susc.ordered_blocks
#check IsingStability.Stopped.Susc.small_gap
#check IsingStability.Stopped.Susc.polylog_chi_bound
#check IsingStability.Stopped.Susc.grid_card
#check IsingStability.Stopped.Susc.grid_mem
#check IsingStability.Stopped.Susc.grid_cover
#check IsingStability.Stopped.Susc.pair_lower
#check IsingStability.Stopped.ClockGrid.Schedule.localN_site
#check IsingStability.Stopped.ClockGrid.Schedule.localN_mono
#check IsingStability.Stopped.ClockGrid.Schedule.reached_bdd
#check IsingStability.Stopped.ClockGrid.Schedule.reached_nonempty
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_le
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_spec
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_pos
#check IsingStability.Stopped.ClockGrid.Schedule.localN_event
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.see_later
#check IsingStability.Stopped.ClockGrid.Schedule.cell_single
#check IsingStability.Stopped.ClockGrid.Schedule.chosenCell_eq
#check IsingStability.Stopped.ClockGrid.Schedule.cell_event
#check IsingStability.Stopped.ClockGrid.Schedule.chosen_event
#check IsingStability.Stopped.ClockGrid.Schedule.markAt_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.timedWord_length
#check IsingStability.Stopped.ClockGrid.Schedule.timedWord_cell
#check IsingStability.Stopped.ClockGrid.Schedule.timedWord_entry
#check IsingStability.Stopped.ClockGrid.Schedule.timedWord_contains
#check IsingStability.Stopped.ClockGrid.Schedule.timedWord_iff
#check IsingStability.Stopped.ClockGrid.Schedule.size_step
#check IsingStability.Stopped.ClockGrid.Schedule.chronological
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_injective
#check IsingStability.Stopped.ClockGrid.holds_of_zero
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_hold
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_initial
#check IsingStability.Stopped.ClockGrid.Schedule.localRun_eq
#check IsingStability.Stopped.ClockGrid.Schedule.latticeSpin_predict
#check IsingStability.Stopped.ClockGrid.Schedule.cone_support
#check IsingStability.Stopped.ClockGrid.Schedule.localRun_stabilizes
#check IsingStability.Stopped.ClockGrid.Schedule.localRun_cost
#check IsingStability.Stopped.ClockGrid.Schedule.latticeGap_centre
#check IsingStability.Stopped.ClockGrid.Schedule.lemma61_lattice
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_window_nonempty
#check IsingStability.Stopped.ClockGrid.Schedule.previous_count
#check IsingStability.Stopped.ClockGrid.Schedule.singleton_form
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_step
#check IsingStability.Stopped.ClockGrid.Schedule.hold_by_count
#check IsingStability.Stopped.ClockGrid.Schedule.lattice_ae
#check IsingStability.Stopped.ClockGrid.mark_empty
#check IsingStability.Stopped.ClockGrid.mark_add
#check IsingStability.Stopped.ClockGrid.markGrid
#check IsingStability.Stopped.ClockGrid.grid_separated
#check IsingStability.Stopped.ClockGrid.grid_total
#check IsingStability.Stopped.ClockGrid.grid_area
#check IsingStability.Stopped.ClockGrid.Schedule.grid_count
#check IsingStability.Stopped.ClockGrid.Schedule.disjoint_poisson
#check IsingStability.Stopped.ClockGrid.markPoisson_atom
#check IsingStability.Stopped.ClockGrid.markPoisson_prob
#check IsingStability.Stopped.ClockGrid.poisson_product
#check IsingStability.Stopped.ClockGrid.Schedule.disjoint_law
#check IsingStability.Stopped.ClockGrid.Schedule.disjoint_law_ae
#check IsingStability.Stopped.Susc.transfer
#check IsingStability.Stopped.Susc.static_blocks
#check IsingStability.Stopped.Susc.static_gap
#check IsingStability.Stopped.Susc.lattice_from_order
#check IsingStability.Stopped.Susc.local_dominates
#check IsingStability.Stopped.Susc.static_region
#check IsingStability.Stopped.Susc.static_full_torus
#check IsingStability.Stopped.Susc.sign_at
#check IsingStability.Stopped.Susc.Sign.mul
#check IsingStability.Stopped.Susc.positive_zero
#check IsingStability.Stopped.Susc.ferro_term
#check IsingStability.Stopped.Susc.twin_term
#check IsingStability.Stopped.Susc.twin_sum
#check IsingStability.Stopped.Susc.positive_half
#check IsingStability.Stopped.Susc.paired
#check IsingStability.Stopped.Susc.griffiths
#check IsingStability.Stopped.Susc.torus_twin
#check IsingStability.Stopped.Susc.corr_nonneg
#check IsingStability.Stopped.Susc.add_interaction
#check IsingStability.Stopped.Susc.corr_self
#check IsingStability.Stopped.Susc.chi_one
#check IsingStability.Stopped.ClockGrid.Schedule.pointAt_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.points_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.cylinder_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.point_count
#check IsingStability.Stopped.ClockGrid.Schedule.finite_sites
#check IsingStability.Stopped.ClockGrid.Schedule.local_finite
#check IsingStability.Stopped.ClockGrid.Schedule.point_law
#check IsingStability.Stopped.ClockGrid.Schedule.point_atoms
#check IsingStability.Stopped.ClockGrid.Schedule.point_positive
#check IsingStability.Stopped.ClockGrid.Schedule.stream_mem
#check IsingStability.Stopped.ClockGrid.Schedule.stream_sorted
#check IsingStability.Stopped.ClockGrid.Schedule.stream_unique
#check IsingStability.Stopped.ClockGrid.Schedule.prefix_eq
#check IsingStability.Stopped.ClockGrid.Schedule.good_ae
#check IsingStability.Stopped.ClockGrid.Schedule.siteBins_injective
#check IsingStability.Stopped.ClockGrid.Schedule.decode_stream
#check IsingStability.Stopped.ClockGrid.Schedule.same_points
#check IsingStability.Stopped.ClockGrid.Schedule.same_points_ae
#check IsingStability.Stopped.ClockGrid.Observation.pi_system
#check IsingStability.Stopped.ClockGrid.Observation.one_read
#check IsingStability.Stopped.ClockGrid.Observation.tape
#check IsingStability.Stopped.ClockGrid.Observation.pack_measurable
#check IsingStability.Stopped.ClockGrid.Observation.pack_eq
#check IsingStability.Stopped.ClockGrid.Observation.eventN
#check IsingStability.Stopped.ClockGrid.Observation.time_measurable
#check IsingStability.Stopped.ClockGrid.Observation.cell_event
#check IsingStability.Stopped.ClockGrid.Observation.chosen_event
#check IsingStability.Stopped.ClockGrid.Observation.value_measurable
#check IsingStability.Stopped.ClockGrid.Observation.readout_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.jointPath_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.jointPath_law
#check IsingStability.Stopped.ClockGrid.Schedule.points_law
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_rank
#check IsingStability.Stopped.ClockGrid.Schedule.arrival_count
#check IsingStability.Stopped.ClockGrid.Schedule.clean_key
#check IsingStability.Stopped.ClockGrid.Schedule.reads_self
#check IsingStability.Stopped.ClockGrid.Schedule.same_external
#check IsingStability.Stopped.ClockGrid.Schedule.same_external_ae
#check IsingStability.Stopped.ClockGrid.Schedule.coupled_points
#check IsingStability.Stopped.ClockGrid.Schedule.measure_strips
#check IsingStability.Stopped.ClockGrid.Schedule.strips_count
#check IsingStability.Stopped.ClockGrid.Schedule.strips_law
#check IsingStability.Stopped.ClockGrid.Schedule.regular_points_ae
#check IsingStability.Stopped.ClockGrid.Schedule.no_arrival_hold
#check IsingStability.Stopped.ClockGrid.Schedule.originDisagreement_eq
#check IsingStability.Stopped.ClockGrid.Schedule.cor62_lattice
#check IsingStability.Stopped.ClockGrid.Schedule.harris_exists

section
open MeasureTheory IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.UniformMark IsingStability.Stopped.ClockGrid.Schedule
open scoped ENNReal
variable {d R : ℕ} {J h β : ℝ} (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (S T : Schedule d J h β) (ω : Space d) (hg : S.Good ω) (k : RingKey d)
    (a b : Span) (hab : a ≤ b) (z : Fin d → ℤ)

example : Measurable (S.arrival k) := S.arrival_measurable hd k
example : Measurable (S.markAt k) := S.markAt_measurable hd k
example : Measurable S.points := S.points_measurable hd
example : ∀ᵐ u ∂common d, S.Good u := S.good_ae hd hJ hb
example : Function.Injective (fun l => S.arrival l ω.1) := S.arrival_injective hg.1 hg.2.1
example : origin < S.arrival k ω.1 := S.arrival_pos hg.1 hg.2.1 k
example : StrictMono (fun n => S.arrival (z,n) ω.1) := (S.arrival_rank hg z).1
example : Tendsto (fun n => S.arrival (z,n) ω.1) atTop atTop := (S.arrival_rank hg z).2
example : {n | S.arrival (z,n) ω.1 ≤ a} = Set.Iio (S.localN ω.1 z a) := S.arrival_count hg z a
example (A : Finset (Fin d → ℤ)) : {l | S.arrival l ω.1 ≤ b ∧ l.1 ∈ A}.Finite :=
  S.local_finite hg.1 hg.2.1 A b
example : bin (clockBins d J h β) (heatThresholds_one _) (S.markAt k ω) = S.chosenCell k ω.1 :=
  S.clean_key hg k
example (L : List (Point d)) :
    ReadsPoints (S.points ω) R a b L ↔ L = S.stream ω R a b := S.stream_unique hg.1 hg.2.1 R hab L
example (E : ClockCube d R → Set Mark) :
    S.points ω (cylinder a b E) = (markedCount E (S.timedWord ω R a b) : ℝ≥0∞) :=
  S.point_count hg.1 hab E
example : ReadsHeat (S.points ω) S.cube ω.1 := S.reads_self hg
example {Ω : Type} (P : Paths Ω d J h β) (t : Ω) (hP : ReadsHeat (S.points ω) P t) :
    ∀ U x, S.cube U ω.1 x = P U t x := S.same_external hg hP
example (η : Space d) (ht : T.Good η) (he : S.points ω = T.points η) :
    ∀ x c y, S.latticeSpin ω.1 x c y = T.latticeSpin η.1 x c y := (S.same_points hg ht he).2.2
example : (common d).map S.points = (common d).map T.points := S.points_law T hd hJ hb
example : (common d).map S.jointPath = (common d).map T.jointPath := S.jointPath_law T hd hJ hb
example : ∀ᵐ u ∂common d, S.RegularPoints u := S.regular_points_ae hd hJ hb
example (c : Bool) (hn : ∀ n, S.arrival (z,n) ω.1 ∉ Set.Ioc a b) :
    S.latticeSpin ω.1 b c z = S.latticeSpin ω.1 a c z := S.no_arrival_hold hg z hab hn c
example (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation S.originDisagreement ↔ StableForAllBudgets d J h β κ :=
  (S.cor62_lattice hd hJ hb κ hk).1
example (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation S.originDisagreement ↔ FixedRangeMixing d J h β κ :=
  (S.cor62_lattice hd hJ hb κ hk).2
example : ∃ U : Schedule d J h β, Measurable U.points ∧
    (∀ᵐ u ∂common d, U.RegularPoints u) ∧ (∀ x : Span, U.latticeGap x = uInfinity d J h β x.val) := by
  obtain ⟨U,h₁,h₂,h₃,_⟩ := harris_exists (h := h) hd hJ hb
  exact ⟨U,h₁,h₂,h₃⟩

variable {I K : Type} [Fintype I] [Fintype K] (u v : I → Span) (hu : ∀ i, u i ≤ v i)
example (E : I → ClockCube d R → Set Mark)
    (hdj : Pairwise (Function.onFun Disjoint (fun i => cylinder (u i) (v i) (E i))))
    (hm : ∀ i x, MeasurableSet (E i x)) :
    (common d).map (fun (w : Space d) i => ⌊(S.points w (cylinder (u i) (v i) (E i))).toReal⌋₊)
    = Measure.pi (fun i => markPoisson (((v i).val-(u i).val) * markArea (E i))) :=
  (S.point_law hd u v hu E hdj hm).2
example (r : I → ℕ) (hs : Separated u v Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (hdj : ∀ i x, Pairwise (Function.onFun Disjoint (fun k => E i k x)))
    (hm : ∀ i k x, MeasurableSet (E i k x)) :
    (common d).map (fun (w : Space d) k => ⌊(S.points w (strips u v E k)).toReal⌋₊)
    = Measure.pi (fun k => markPoisson (∑ i, ((v i).val-(u i).val) * markArea (E i k))) :=
  (S.strips_law hd hu hs E hdj hm).2
end



section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.UniformMark MeasureTheory Filter Topology
open scoped ENNReal
variable {d R U n : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Paths Ω d J h β}
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (S : Schedule d J h β)
    {t : Seed} {a b : Span} {ω : Space d} {k : RingKey d}

example (hr : R ≤ U) (w : Record d J h β U) (hw : reach hr w) :
    outside hr w :=
  outside_of_reach hr w hw

example (hp : HeatLaw μ P) (hd : 0 < d) (hr : R ≤ U)
    (x : Span) (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    μ {t | outside hr (P U t x).1} ≤ ENNReal.ofReal (clockTail d R m x.val) :=
  hp.outside_risk hd hr x m hm hbuf

example (hp : HeatLaw μ P) (hd : 0 < d)
    (R : ℕ) (T : Span) :
    ∀ᵐ t ∂μ, ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U, ¬outside hr (P U t T).1 :=
  hp.eventually_inside hd R T

example (hp : HeatLaw μ P) (hd : 0 < d)
    (hc : ∀ᵐ t ∂μ, CoherentPath P t) : ∀ᵐ t ∂μ, FiniteCones P t :=
  hp.finite_cones hd hc

example (hp : HeatLaw μ P) (hd : 0 < d)
    (hc : ∀ᵐ t ∂μ, CoherentPath P t) (hr : R ≤ U) (T : Span)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    μ {t | ∃ x : Span, x ≤ T ∧ ¬Determines hr (P U t x) (P R t x)} ≤
      ENNReal.ofReal (clockTail d R m T.val) :=
  hp.uniform_prediction_cost hd hc hr T m hm hbuf

example {t : Ω} (hc : FiniteCones P t)
    {Ω' : Type} {Q : Paths Ω' d J h β} {u : Ω'} (hq : CoherentPath Q u)
    (he : ∀ U x, (P U t x).1 = (Q U u x).1) :
    ∀ R x, P R t x = Q R u x :=
  hc.same_clock hq he

example (z : Fin d → ℤ) : latticeSite (innerSite z) = z :=
  innerSite_lattice z

example (z : Fin d → ℤ) :
    torusDepth (clockCentre d (innerRadius z)) (innerSite z) < innerRadius z :=
  innerSite_depth z

example (J h β : ℝ) (i : ClockCube d R)
    (hi : torusDepth (clockCentre d R) i < R+1) (σ : Spin (Fin d → ℤ)) :
    latticeProb J h β (latticeSite i) σ = torusProb J h β i (σ ∘ latticeSite) :=
  latticeProb_site J h β i hi σ

example (t : Seed) (x : Span) (b : Bool) (i : ClockCube d R) :
    S.latticeSpin t x b (latticeSite i) = (S.cube R t x).2 b i :=
  S.latticeSpin_site t x b i

example (hd : 0 < d) :
    Measurable (fun p : Span × Seed => S.latticeSpin p.2 p.1) :=
  S.latticeSpin_joint hd

example (hab : a ≤ b) (i : ClockCube d R) (m : ↥(clockBins d J h β))
    (he : S.rings R a b t = clockAppend _ (clockEmpty _) i m)
    (hi : torusDepth (clockCentre d R) i < R) (c : Bool) (j : ClockCube d R)
    (hj : torusDepth (clockCentre d R) j < R+1)
    (hc : Clean (S.cube R t b).1) (v : Tape d) :
    S.latticeSpin t b c (latticeSite j) =
      heatRing (latticeProb J h β) (some (latticeSite i))
        (S.actualMark t v a i m).val (S.latticeSpin t a c) (latticeSite j) :=
  S.one_ring hab i m he hi c j hj hc v

example (ht : CoherentPath S.cube t) (c : Bool) (z : Fin d → ℤ) :
    S.latticeSpin t origin c z = c :=
  S.latticeSpin_initial ht c z

example :
    ∀ᵐ ω ∂common d, ∀ R (T : Span), ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U,
      ∀ x : Span, x ≤ T → ∀ c i,
      S.latticeSpin ω.1 x c (latticeSite i) = S.localRun ω x U c (clockInclude d hr i) :=
  S.localRun_stabilizes hd hJ hb

example (hr : R ≤ U) (T : Span) (m : ℕ)
    (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    common d {ω | ∃ x : Span, x ≤ T ∧ ∃ c i,
      S.latticeSpin ω.1 x c (latticeSite i) ≠ S.localRun ω x U c (clockInclude d hr i)} ≤
        ENNReal.ofReal (clockTail d R m T.val) :=
  S.localRun_cost hd hJ hb hr T m hm hbuf

example (x : Span) (R : ℕ) (hr : 1 ≤ R) (L : ℕ) (hl : 2*R+3 ≤ L) :
    S.latticeGap x = uInfinity d J h β x.val ∧
    |uTorus d L (by omega) J h β x.val - S.latticeGap x| ≤ speedTheta d R x.val ∧
    Tendsto (sideGap d J h β x.val) atTop (𝓝 (S.latticeGap x)) :=
  S.lemma61_lattice hd hJ hb x R hr L hl

example (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1)
    (hc : ∀ R x, Clean (S.cube R ω.1 x).1) (k : RingKey d) :
    ∃ u : Span, u < S.arrival k ω.1 ∧ ∀ y : Span, u ≤ y → y < S.arrival k ω.1 →
      ∀ c, S.latticeSpin ω.1 (S.arrival k ω.1) c k.1 =
        decide ((S.markAt k ω).val ≤ latticeProb J h β k.1 (S.latticeSpin ω.1 y c)) :=
  S.arrival_step ht ho hc k

example {t : Seed} {a b : Span} (hab : a ≤ b) (z : Fin d → ℤ)
    (hz : S.localN t z a = S.localN t z b) (c : Bool) :
    S.latticeSpin t b c z = S.latticeSpin t a c z :=
  S.hold_by_count hab z hz c

example (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∀ᵐ ω ∂common d, FiniteCones S.cube ω.1 ∧ (∀ R x, Valid S ω R x) ∧
      (∀ c z, S.latticeSpin ω.1 origin c z = c) ∧
      (∀ k : RingKey d, ∃ u : Span, u < S.arrival k ω.1 ∧
        ∀ y : Span, u ≤ y → y < S.arrival k ω.1 →
        ∀ c, S.latticeSpin ω.1 (S.arrival k ω.1) c k.1 =
          decide ((S.markAt k ω).val ≤ latticeProb J h β k.1 (S.latticeSpin ω.1 y c))) ∧
      (∀ R (T : Span), ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U, ∀ x : Span, x ≤ T → ∀ c i,
        S.latticeSpin ω.1 x c (latticeSite i) = S.localRun ω x U c (clockInclude d hr i)) :=
  S.lattice_ae hd hJ hb
end


section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.UniformMark MeasureTheory
open scoped ENNReal
variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ}
    (S : Schedule d J h β) (hd : 0 < d)
    {K I : Type} [Fintype I] [Fintype K]
    (E : ClockCube d R → Set Mark) (x y : TrueWord d R s)

example : markedCount (fun _ => ∅) y = 0 := mark_empty y

example : markedCount E (x ++ y) = markedCount E x + markedCount E y :=
  mark_add E x y

example : 0 ≤ markArea E := markArea_nonneg E

example : ENNReal.ofReal (markArea E) = ∑ x, unitLaw (E x) := markArea_value E

example (g : ClockCube d R → Mark → K) (hg : ∀ k x, MeasurableSet (labelSet g k x)) :
    (∑ k, markArea (labelSet g k)) = Fintype.card (ClockCube d R) := labelArea_sum g hg

example (f : I → ℕ → ℝ≥0∞) :
    (∑' c : I → ℕ, ∏ i, f i (c i)) = ∏ i, ∑' m, f i m := tsum_counts f

example (t : ℝ) (ht : 0 ≤ t) : (∑' m, ENNReal.ofReal (poissonWeight t m)) = 1 :=
  poisson_mass_sum t ht

example (t : ℝ) (ht : 0 ≤ t) : markPoisson t {n} = ENNReal.ofReal (poissonWeight t n) :=
  markPoisson_atom t ht n

example (t : ℝ) : IsProbabilityMeasure (markPoisson t) := markPoisson_prob t

example (ρ : I → ℝ) (hρ : ∀ i, 0 ≤ ρ i) [Fintype (Alloc I n)] :
    (∑ v : Alloc I n, ∏ i, ENNReal.ofReal (poissonWeight (ρ i) (v.val i))) =
    ENNReal.ofReal (poissonWeight (∑ i, ρ i) n) := poisson_superposition ρ hρ n

example (u : ℕ → Span) (hu : Monotone u) {p q N : ℕ} (hp : p ≤ q) (hq : q ≤ N)
    (ω : Space d) :
    (∑ i : Fin N, markedCount (slab p q i E) (S.markedRings R (u i) (u (i.val+1)) ω)) =
    markedCount E (S.markedRings R (u p) (u q) ω) := S.grid_count u hu hp hq E ω

example (u : ℕ → Span) {p q N : ℕ} (hp : p ≤ q) (hq : q ≤ N) :
    (∑ i : Fin N, ((u (i.val+1)).val-(u i).val) * markArea (slab p q i E)) =
    ((u q).val-(u p).val) * markArea E := grid_area u hp hq E

variable {a b : I → Span} {r : I → ℕ} (hab : ∀ i, a i ≤ b i)
    (hs : Separated a b Finset.univ)
    (B : ∀ i, K → ClockCube d (r i) → Set Mark)
    (hdj : ∀ i x, Pairwise (Function.onFun Disjoint (fun k => B i k x)))
    (hm : ∀ i k x, MeasurableSet (B i k x))

example (c : I → K → ℕ) : common d {ω | ∀ i k, markedCount (B i k)
    (S.markedRings (r i) (a i) (b i) ω) = c i k} =
    ∏ i, ∏ k, ENNReal.ofReal (poissonWeight (((b i).val-(a i).val) * markArea (B i k)) (c i k)) :=
  (S.marked_poisson hd hab hs B hdj hm c).2

example (c : K → ℕ) : common d {ω | ∀ k, (∑ i, markedCount (B i k)
    (S.markedRings (r i) (a i) (b i) ω)) = c k} =
    ∏ k, ENNReal.ofReal (poissonWeight
      (∑ i, ((b i).val-(a i).val) * markArea (B i k)) (c k)) :=
  (S.unions_poisson hd hab hs B hdj hm c).2

variable (l u : K → Span) (hlu : ∀ k, l k ≤ u k)
    (A : K → ClockCube d R → Set Mark)
    (hA : Pairwise (Function.onFun Disjoint (fun k => markBox (l k) (u k) (A k))))
    (hmA : ∀ k x, MeasurableSet (A k x))

example (c : K → ℕ) : common d {ω | ∀ k, markedCount (A k)
    (S.markedRings R (l k) (u k) ω) = c k} =
    ∏ k, ENNReal.ofReal (poissonWeight (((u k).val-(l k).val) * markArea (A k)) (c k)) :=
  (S.disjoint_poisson hd l u hlu A hA hmA c).2

example : Measurable (fun (ω : Space d) k => markedCount (A k)
    (S.markedRings R (l k) (u k) ω)) := (S.disjoint_law hd l u hlu A hA hmA).1

example : (common d).map (fun (ω : Space d) k => markedCount (A k)
    (S.markedRings R (l k) (u k) ω)) = Measure.pi
      (fun k => markPoisson (((u k).val-(l k).val) * markArea (A k))) :=
  (S.disjoint_law hd l u hlu A hA hmA).2

example (X : Space d → K → ℕ) (hX : ∀ᵐ ω ∂common d, ∀ k,
    X ω k = markedCount (A k) (S.markedRings R (l k) (u k) ω)) :
    AEMeasurable X (common d) ∧ (common d).map X = Measure.pi
      (fun k => markPoisson (((u k).val-(l k).val) * markArea (A k))) :=
  S.disjoint_law_ae hd l u hlu A hA hmA X hX
end


section
open IsingStability.Stopped.Susc
variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ) (A : Finset (TorusSite d L))
example (f : Spin (TorusSite d L) → ℝ) (h0 : ∑ x, gibbsProb J 0 β x * f x = 0) :
    mswSpectralGap d L (β*J) * (∑ x, gibbsProb J 0 β x * f x ^ 2) ≤ energy J β f :=
  poincare hl J β f h0
example : ∑ x : Spin (TorusSite d L), gibbsProb J 0 β x * magnet x = 0 :=
  magnet_mean J β d L
example : 0 < chi d L J β := chi_pos hl J β d
example : mswSpectralGap d L (β*J) * chi d L J β + slack d L J β / Susc.volume d L ≤ 1 :=
  adjusted_bound hl J β d
example : mswSpectralGap d L (β*J) * chi d L J β ≤ 1 := product_bound hl J β d
example : mswSpectralGap d L (β*J) ≤ (chi d L J β)⁻¹ := gap_bound hl J β d
example : second J β A = ∑ i ∈ A, ∑ k ∈ A, corr J β i k := second_eq J β A
example : absolute J β A ^ 2 ≤ second J β A := square_le J β A
example : mswSpectralGap d L (β*J) * second J β A ≤ A.card := block_bound hl J β A
example {m : ℝ} (hm : 0 < m) (ha : A.Nonempty) (h : m * A.card ≤ absolute J β A) :
    mswSpectralGap d L (β*J) ≤ 1 / (m^2 * A.card) := abs_gap hl A hm ha h
example (hs : ChiDiverges d J β) : ArbitrarilySmallGap d (β*J) := small_gap (chi_blocks hs)
example (hs : Ordered d J β) : ArbitrarilySmallGap d (β*J) := small_gap (ordered_blocks hs)
example (hs : StaticInput d J β) : ArbitrarilySmallGap d (β*J) := static_gap hs
example (hd : 0 < d) (G : PhaseSite d → ℝ) (hc : Dominates d J β G)
    {m : ℝ} (hm : 0 < m) (hg : ∀ z, m^2 ≤ G z) : ArbitrarilySmallGap d (β*J) :=
  static_gap (lattice_from_order hd G hc hm hg)
example (hd : 0 < d) (h βc κ : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 2 ≤ d → h = 0 → β = βc → StaticInput d J β)
    (ho : 2 ≤ d → h = 0 → βc < β → Ordered d J β ∨ StaticInput d J β)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc :=
  static_region hd J h β βc κ hJ hb hk hc ho hp
example (hJ : 0 ≤ J) (hb : 0 ≤ β) (i j : TorusSite d L) : 0 ≤ corr J β i j :=
  corr_nonneg hJ hb i j
example (hJ : 0 ≤ J) (hb : 0 ≤ β) : 1 ≤ chi d L J β := chi_one hl hJ hb d
example {V : Type} [Fintype V] [DecidableEq V] {f g H : Spin V → ℝ}
    (h : Twin H) (hf : Sign f) (hg : Sign g) :
    (∑ x, f x * Real.exp (H x)) * (∑ x, g x * Real.exp (H x)) ≤
    (∑ x, f x * g x * Real.exp (H x)) * (∑ x, Real.exp (H x)) := griffiths h hf hg
end

