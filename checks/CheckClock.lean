import IncrementGrid
import IncrementProfile
import IncrementPoisson
import IncrementWord
import IncrementRead
import IncrementFresh
import IncrementLaw
import IncrementSplit
import IncrementIndependent
import IncrementMixed
import IncrementCounts
import RecheckFlat
import RecheckTag
import RecheckSharp
import RecheckDrop
import RecheckSpectator
import RecheckVolterra
import RecheckExternal
import RecheckConstant
import RecheckVolume
import UniformMarkRaw
import UniformMarkBins
import UniformMarkPartition
import UniformMarkPath
import UniformMarkJoint
import UniformMarkRead
import UniformMarkSpread
import UniformMarkRestore
import UniformMarkLift
import UniformMarkInput
import UniformMarkObserver
import UniformMarkSampleLaw
import UniformMarkSampleGap
import UniformMarkSampleWindow
import UniformMarkExternal
import ClockMarkRelaxation
import IncrementBad
import IncrementRaw
import IncrementRisk
import ClockPathLaw
import PhaseSlice
import UniformMarkCube
import FullTorus
import Corollary82
import TransverseStability

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.zeroBathPlain
#print IsingStability.Stopped.MRSCTFinite
#print IsingStability.Stopped.VolterraAt
#print IsingStability.Stopped.volterraEnvelope
#print IsingStability.Stopped.coverMargin
#print IsingStability.Stopped.SparseGapUpper
#print IsingStability.Stopped.PointCDR
#print IsingStability.Stopped.halfContrast
#print IsingStability.Stopped.UniformMark.law
#print IsingStability.Stopped.UniformMark.Input
#print IsingStability.Stopped.UniformMark.External
#print IsingStability.Stopped.UniformMark.disagreement
#print IsingStability.Stopped.ClockGrid.Separated
#print IsingStability.Stopped.ClockGrid.Schedule.rings
#print IsingStability.Stopped.ClockGrid.HeatLaw
#print IsingStability.Stopped.ClockGrid.PoissonSlices
#print IsingStability.Stopped.ClockGrid.RightLocal
#print IsingStability.Stopped.ClockGrid.SameClocks
#check IsingStability.Stopped.ClockGrid.truncate
#check IsingStability.Stopped.ClockGrid.past_cuts
#check IsingStability.Stopped.ClockGrid.step_record
#check IsingStability.Stopped.ClockGrid.profile_exists
#check IsingStability.Stopped.ClockGrid.sum_cells
#check IsingStability.Stopped.ClockGrid.profile_weight
#check IsingStability.Stopped.ClockGrid.length_weight
#check IsingStability.Stopped.ClockGrid.suffix_concat
#check IsingStability.Stopped.ClockGrid.suffix_diag
#check IsingStability.Stopped.ClockGrid.Schedule.rings_refl
#check IsingStability.Stopped.ClockGrid.Schedule.rings_prefix
#check IsingStability.Stopped.ClockGrid.Schedule.rings_continue
#check IsingStability.Stopped.ClockGrid.Schedule.rings_glue
#check IsingStability.Stopped.ClockGrid.Schedule.rings_clip
#check IsingStability.Stopped.ClockGrid.Schedule.withEnds_seen
#check IsingStability.Stopped.ClockGrid.Schedule.readEnds_eq
#check IsingStability.Stopped.ClockGrid.Schedule.readEnds_mass
#check IsingStability.Stopped.ClockGrid.Schedule.fresh
#check IsingStability.Stopped.ClockGrid.Schedule.segment_law
#check IsingStability.Stopped.ClockGrid.zero_weight
#check IsingStability.Stopped.ClockGrid.Schedule.segment_map
#check IsingStability.Stopped.ClockGrid.Schedule.segment_atom
#check IsingStability.Stopped.ClockGrid.Schedule.segment_event
#check IsingStability.Stopped.ClockGrid.Schedule.fresh_event
#check IsingStability.Stopped.ClockGrid.last_before
#check IsingStability.Stopped.ClockGrid.Schedule.split_last
#check IsingStability.Stopped.ClockGrid.Schedule.disjoint_events
#check IsingStability.Stopped.ClockGrid.Schedule.mixed_events
#check IsingStability.Stopped.ClockGrid.Schedule.mixed_law
#check IsingStability.Stopped.ClockGrid.Schedule.ordered_disjoint
#check IsingStability.Stopped.ClockGrid.Schedule.site_poisson
#check IsingStability.Stopped.ClockGrid.Schedule.total_poisson
#check IsingStability.Stopped.flatState_entry
#check IsingStability.Stopped.flatState_at
#check IsingStability.Stopped.flatVector_trace
#check IsingStability.Stopped.flatState_pair
#check IsingStability.Stopped.flatState_state
#check IsingStability.Stopped.flatState_proj
#check IsingStability.Stopped.projection_reflect
#check IsingStability.Stopped.projection_test
#check IsingStability.Stopped.tagged_injective
#check IsingStability.Stopped.tagged_flip_expect
#check IsingStability.Stopped.tagged_pinch_expect
#check IsingStability.Stopped.tagged_expect
#check IsingStability.Stopped.tagged_exact
#check IsingStability.Stopped.zeroBath_one_qubit
#check IsingStability.Stopped.dropUnit_invariant
#check IsingStability.Stopped.trace_in_diamond
#check IsingStability.Stopped.dropUnit_attains
#check IsingStability.Stopped.copySpin_label
#check IsingStability.Stopped.copySpin_separated
#check IsingStability.Stopped.zeroBath_spectator
#check IsingStability.Stopped.zeroBath_plain_of_card
#check IsingStability.Stopped.zeroBath_plain_trace
#check IsingStability.Stopped.volterra_uniform
#check IsingStability.Stopped.volterra_exponential
#check IsingStability.Stopped.LocalCover.target_gkls
#check IsingStability.Stopped.MRSCTFinite.explicit
#check IsingStability.Stopped.MRSCTFinite.uniform
#check IsingStability.Stopped.coverMargin_pos
#check IsingStability.Stopped.appendix_opt_explicit
#check IsingStability.Stopped.torus_has_space
#check IsingStability.Stopped.zeroBath_no_extra
#check IsingStability.Stopped.zeroBath_torus_trace_exact
#check IsingStability.Stopped.UniformMark.unitLaw_apply
#check IsingStability.Stopped.UniformMark.unitLaw_one
#check IsingStability.Stopped.UniformMark.unitLaw_interval
#check IsingStability.Stopped.UniformMark.bin_cell
#check IsingStability.Stopped.UniformMark.bin_iff
#check IsingStability.Stopped.UniformMark.bin_test
#check IsingStability.Stopped.UniformMark.bin_measurable
#check IsingStability.Stopped.UniformMark.bin_law
#check IsingStability.Stopped.UniformMark.independent
#check IsingStability.Stopped.UniformMark.rectangles
#check IsingStability.Stopped.UniformMark.bins_eq_pi
#check IsingStability.Stopped.UniformMark.bins_measurable
#check IsingStability.Stopped.UniformMark.product_nonneg
#check IsingStability.Stopped.UniformMark.law_bins
#check IsingStability.Stopped.UniformMark.record
#check IsingStability.Stopped.UniformMark.split
#check IsingStability.Stopped.UniformMark.split_all
#check IsingStability.Stopped.UniformMark.split_real
#check IsingStability.Stopped.UniformMark.positive_witness
#check IsingStability.Stopped.UniformMark.split_zero
#check IsingStability.Stopped.UniformMark.ring_eq
#check IsingStability.Stopped.UniformMark.run_eq
#check IsingStability.Stopped.UniformMark.follow_iff
#check IsingStability.Stopped.UniformMark.history_iff
#check IsingStability.Stopped.UniformMark.history_of_support
#check IsingStability.Stopped.UniformMark.total
#check IsingStability.Stopped.UniformMark.finite
#check IsingStability.Stopped.UniformMark.total_real
#check IsingStability.Stopped.UniformMark.real_rectangles
#check IsingStability.Stopped.UniformMark.project_nonneg
#check IsingStability.Stopped.UniformMark.project_marginal
#check IsingStability.Stopped.UniformMark.project_support
#check IsingStability.Stopped.UniformMark.project_terminal
#check IsingStability.Stopped.UniformMark.window_to_site
#check IsingStability.Stopped.UniformMark.spread_apply
#check IsingStability.Stopped.UniformMark.spread_fibre
#check IsingStability.Stopped.UniformMark.spread_read
#check IsingStability.Stopped.UniformMark.spread_ae
#check IsingStability.Stopped.UniformMark.spread_sum
#check IsingStability.Stopped.UniformMark.weight_zero
#check IsingStability.Stopped.UniformMark.weighted_read
#check IsingStability.Stopped.UniformMark.restore_marginal
#check IsingStability.Stopped.UniformMark.project_restore
#check IsingStability.Stopped.UniformMark.restore_legal
#check IsingStability.Stopped.UniformMark.lift
#check IsingStability.Stopped.UniformMark.site_to_window
#check IsingStability.Stopped.UniformMark.window_iff_site
#check IsingStability.Stopped.UniformMark.input_iff_siteClock
#check IsingStability.Stopped.UniformMark.input_iff_marked
#check IsingStability.Stopped.UniformMark.exists_limit
#check IsingStability.Stopped.UniformMark.input_iff_limit
#check IsingStability.Stopped.UniformMark.identification
#check IsingStability.Stopped.UniformMark.by_values
#check IsingStability.Stopped.UniformMark.by_values_real
#check IsingStability.Stopped.UniformMark.Observer.word_measurable
#check IsingStability.Stopped.UniformMark.Observer.marked_measurable
#check IsingStability.Stopped.UniformMark.Observer.gap_measurable
#check IsingStability.Stopped.UniformMark.Observer.read_nonneg
#check IsingStability.Stopped.UniformMark.Observer.marked_mass
#check IsingStability.Stopped.UniformMark.Observer.read_marginal
#check IsingStability.Stopped.UniformMark.Observer.read_support
#check IsingStability.Stopped.UniformMark.Observer.read_gap
#check IsingStability.Stopped.UniformMark.Observer.word_gap
#check IsingStability.Stopped.UniformMark.Observer.count_gap
#check IsingStability.Stopped.UniformMark.Observer.sum_gap
#check IsingStability.Stopped.UniformMark.Observer.site
#check IsingStability.Stopped.UniformMark.Observer.window
#check IsingStability.Stopped.UniformMark.external_input
#check IsingStability.Stopped.UniformMark.external_identification
#check IsingStability.Stopped.UniformMark.external_probability
#check IsingStability.Stopped.UniformMark.external_agree
#check IsingStability.Stopped.ClockGrid.external_window
#check IsingStability.Stopped.ClockGrid.external_iff_stable
#check IsingStability.Stopped.ClockGrid.ambiguous_bound
#check IsingStability.Stopped.ClockGrid.Schedule.marked_intervals
#check IsingStability.Stopped.ClockGrid.predict_correct
#check IsingStability.Stopped.ClockGrid.reach_bound
#check IsingStability.Stopped.ClockGrid.on_support
#check IsingStability.Stopped.ClockGrid.atom_test
#check IsingStability.Stopped.ClockGrid.Schedule.heat_law
#check IsingStability.Stopped.ClockGrid.HeatLaw.prediction
#check IsingStability.Stopped.ClockGrid.HeatLaw.risk
#check IsingStability.Stopped.ClockGrid.HeatLaw.forced
#check IsingStability.Stopped.ClockGrid.HeatLaw.same_at
#check IsingStability.Stopped.ClockGrid.SameClocks.symm
#check IsingStability.Stopped.ClockGrid.HeatLaw.screened
#check IsingStability.Stopped.ClockGrid.HeatLaw.screen_cost
#check IsingStability.Stopped.ClockGrid.Schedule.right_local
#check IsingStability.Stopped.ClockGrid.HeatLaw.indistinguishable
#check IsingStability.Stopped.ClockGrid.HeatLaw.cylinder_le
#check IsingStability.Stopped.ClockGrid.HeatLaw.cylinder_eq
#check IsingStability.Stopped.ClockGrid.HeatLaw.joint_eq
#check IsingStability.Stopped.ClockGrid.piece_order
#check IsingStability.Stopped.ClockGrid.piece_disjoint
#check IsingStability.Stopped.ClockGrid.read_pieces
#check IsingStability.Stopped.ClockGrid.PoissonSlices.test
#check IsingStability.Stopped.ClockGrid.PoissonSlices.same
#check IsingStability.Stopped.ClockGrid.Schedule.origin_empty
#check IsingStability.Stopped.ClockGrid.Schedule.slices
#check IsingStability.Stopped.ClockGrid.Schedule.transfer
#check IsingStability.Stopped.MSWInput.sparse
#check IsingStability.Stopped.CDRInput.point
#check IsingStability.Stopped.point_weak_mixing
#check IsingStability.Stopped.sparse_gap_no_poly
#check IsingStability.Stopped.point_rapid_requires_region
#check IsingStability.Stopped.point_classical_relaxation
#check IsingStability.Stopped.point_full_torus
#check IsingStability.Stopped.point_marked_full
#check IsingStability.Stopped.point_full_of_process
#check IsingStability.Stopped.UniformMark.cube_lift

section
open MeasureTheory IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open scoped ENNReal
variable {d : ℕ} {J h β : ℝ} (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J)
    (hb : 0 ≤ β) (R : ℕ) {a b c : Span}
    {I : Type} (r : I → ℕ) (s : Finset I) {u v : I → Span}
    (hu : ∀ i ∈ s, u i ≤ v i) (hs : Separated u v s)

example (t : Seed) : S.rings R a a t = clockEmpty _ := S.rings_refl R a t

example (ha : a ≤ b) (hc : b ≤ c) (t : Seed) :
    clockConcat _ (S.rings R a b t) (S.rings R b c t) = S.rings R a c t :=
  S.rings_glue R ha hc t

example {U : ℕ} (hr : R ≤ U) (ha : a ≤ b) (t : Seed) :
    clockClip _ (clockInclude d hr) (S.rings U a b t) = S.rings R a b t :=
  S.rings_clip hr ha t

example (ha : a ≤ b) (w : Record d J h β R) :
    seedLaw {t | S.rings R a b t = w} =
      ENNReal.ofReal (clockRecordWeight _ (b.val-a.val) w) := (S.segment_atom hd R ha w).2

example [Fintype I] (x : I → Span) (hab : a < b)
    (hx : ∀ i, x i ≤ a) (F : (I → Shot d J h β R) → Prop) (E : Record d J h β R → Prop) :
    seedLaw {t | F (fun i => S.cube R t (x i)) ∧ E (S.rings R a b t)} =
      seedLaw {t | F (fun i => S.cube R t (x i))} * seedLaw {t | E (S.rings R a b t)} :=
  S.fresh_event hd R x hab hx F E

example (E : ∀ i, Record d J h β (r i) → Prop) :
    seedLaw {t | ∀ i ∈ s, E i (S.rings (r i) (u i) (v i) t)} =
      ∏ i ∈ s, seedLaw {t | E i (S.rings (r i) (u i) (v i) t)} :=
  S.mixed_events hd r s hu hs E

example (w : ∀ i, Record d J h β (r i)) :
    MeasurableSet {t | ∀ i ∈ s, S.rings (r i) (u i) (v i) t = w i} ∧
    seedLaw {t | ∀ i ∈ s, S.rings (r i) (u i) (v i) t = w i} =
      ∏ i ∈ s, ENNReal.ofReal (clockRecordWeight _ ((v i).val-(u i).val) (w i)) :=
  S.ordered_disjoint hd r s hu hs w

example (k : ∀ i, ClockCube d (r i) → ℕ) :
    seedLaw {t | ∀ i ∈ s, profile (S.rings (r i) (u i) (v i) t) = k i} =
      ∏ i ∈ s, ENNReal.ofReal (∏ y, poissonWeight ((v i).val-(u i).val) (k i y)) :=
  (S.site_poisson hd r s hu hs k).2

example (k : I → ℕ) :
    seedLaw {t | ∀ i ∈ s, (S.rings (r i) (u i) (v i) t).1 = k i} =
      ∏ i ∈ s, ENNReal.ofReal (poissonWeight
        ((Fintype.card (ClockCube d (r i)):ℝ)*((v i).val-(u i).val)) (k i)) :=
  (S.total_poisson hd r s hu hs k).2

example (w : ∀ i, Record d J h β (r i)) :
    seedLaw {t | ∀ i ∈ s, S.rings (r i) (u i) (v i) t = w i} =
      ∏ i ∈ s, (ENNReal.ofReal (orderedClockMass (ClockCube d (r i))
        ((v i).val-(u i).val) (w i).1) *
          UniformMark.law (w i).1 {z | UniformMark.bins (clockBins d J h β)
            (heatThresholds_one _) z = (w i).2.2}) :=
  S.marked_intervals hd r s hu hs w

example : HeatLaw seedLaw S.cube := S.heat_law hd hJ hb
example : RightLocal seedLaw S.cube := S.right_local
example : PoissonSlices seedLaw S.cube := S.slices hd hJ hb

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {P T : Paths Ω d J h β} {Q : Paths Ω' d J h β} (hp : HeatLaw μ P)
    (hw : PoissonSlices μ P)

example : ∀ᵐ t ∂μ, ∃ (U : ℕ) (hr : R ≤ U), ¬reach hr (P U t a).1 := hp.forced hd R a

example (hq : HeatLaw μ T) (hr : RightLocal μ P) (ht : RightLocal μ T)
    (he : ∀ U q, ∀ᵐ t ∂μ, (P U t (asSpan q)).1 = (T U t (asSpan q)).1) :
    ∀ᵐ t ∂μ, ∀ R x, P R t x = T R t x := hp.indistinguishable hq hd hr ht he

example (hq : PoissonSlices ν Q) : SameClocks μ P ν Q := hw.same hq

example [Fintype I] (hq : HeatLaw ν Q) (hq' : PoissonSlices ν Q) (x : I → Span)
    (f : (∀ i, Shot d J h β (r i)) → Prop) :
    μ {t | f (fun i => P (r i) t (x i))} = ν {t | f (fun i => Q (r i) t (x i))} :=
  hp.joint_eq hq hd (hw.same hq') r x f

example [Fintype I] (x : I → Span) (f : (∀ i, Shot d J h β (r i)) → Prop) :
    μ {t | f (fun i => P (r i) t (x i))} = seedLaw {t | f (fun i => S.cube (r i) t (x i))} :=
  S.transfer hd hJ hb hp hw r x f

variable [IsProbabilityMeasure μ] (C : ℝ → Ω → Bool → Bool) (he : UniformMark.External μ d J h β C)

example (t : ℝ) (ht : 0 ≤ t) (hR : 1 ≤ R) (L : ℕ) (hsize : 2*R+3 ≤ L) :
    |uTorus d L (by omega) J h β t - UniformMark.disagreement μ C t| ≤ speedTheta d R t ∧
    Tendsto (sideGap d J h β t) atTop (𝓝 (UniformMark.disagreement μ C t)) :=
  external_window μ hd J h β hJ hb C he t ht R hR L hsize

example (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation (UniformMark.disagreement μ C) ↔ StableForAllBudgets d J h β κ :=
  external_iff_stable μ hd J h β hJ hb C he κ hk
end


section
open IsingStability.Stopped.UniformMark MeasureTheory
open scoped ENNReal
variable {A Ω : Type} [Fintype A] [DecidableEq A] [MeasurableSpace Ω]
    {n d : ℕ} {J h β : ℝ} (s : Finset ℝ) (h1 : 1 ∈ s)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (p : A → Spin A → ℝ) (hp : ∀ i σ, p i σ ∈ s)
    (depth : A → ℕ) (k : ℕ) (x : A) (u : Fin n → A) (v : Fin n → Mark)
    (W U : Bool → Spin A) (m : Fin n → ↥s) (t : ℝ) (ht : 0 ≤ t)
    (q : ClockJoint A s) (hq : ∀ l a b Y, 0 ≤ q l a b Y)
    (hm : ClockMarginals s t q) (hl : ClockSupport s p depth k q)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Observer Ω A) (hX : X.Sample μ p depth k t)
    (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (C : ℝ → Ω → Bool → Bool)
    (hC : External μ d J h β C)

example : unitLaw Set.univ = 1 := unitLaw_one

example (w : Mark) : w.val ∈ clockCell s (bin s h1 w) := bin_cell s h1 w

example (a : ↥s) :
    unitLaw {w | bin s h1 w = a} = ENNReal.ofReal (Midpoint.mass s a.val) :=
  bin_law s h1 a (hs _ a.property).2

example (E : Fin n → Set Mark) (f : Finset (Fin n)) :
    law n ((f : Set (Fin n)).pi E) = ∏ j ∈ f, unitLaw (E j) := independent E f

example (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) :
    law n {r | ∀ i, (r i).val ∈ Set.Ioc (a i) (b i)} = ∏ i, ENNReal.ofReal (b i-a i) :=
  rectangles a b ha hb

example : law n {w | bins s h1 w = m} = ENNReal.ofReal (cellProduct s m) :=
  law_bins s h1 hs m

example (r : ClockRecord A s) :
    ENNReal.ofReal (orderedClockMass A t r.1) * law r.1 {w | bins s h1 w = r.2.2} =
      ENNReal.ofReal (clockRecordWeight s t r) := UniformMark.record s h1 hs t ht r

example (z : Spin A) : run p u v z = heatRun p s (clockEncode s (u,bins s h1 v)) z :=
  run_eq s h1 p hp u v z

example : follow p depth k W u v U ↔
    clockFollow s p depth k W (clockEncode s (u,bins s h1 v)) U :=
  follow_iff s h1 p hp depth k W u v U

example : rawHistory p depth k u (fun i => (v i).val) U ↔
    localHistory s p depth k (clockEncode s (u,bins s h1 v)) U :=
  history_iff s h1 p hp depth k u v U

example : Marginal t (restore s h1 q) := restore_marginal s h1 hs t q hq hm

example : Legal p depth k (restore s h1 q) := restore_legal s h1 p hp depth k q hq hl

example : project s h1 (restore s h1 q) = q := project_restore s h1 hs t q hq hm

example : ∃ Q : Joint A, Marginal t Q ∧ Legal p depth k Q ∧ project s h1 Q = q :=
  lift s h1 hs p hp depth k t q hq hm hl

example (Q : Joint A) (hQ : Marginal t Q) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1) (hab : ∀ i, a i ≤ b i) :
    (∑ V, (Q n u V {r | ∀ i, (r i).val ∈ Set.Ioc (a i) (b i)}).toReal) =
      orderedClockMass A t n * ∏ i, (b i-a i) := real_rectangles t Q hQ n u ht a b ha hb hab

example (y : ℝ) : Window p depth k x t y ↔ SiteClockWindow s p depth k x t y :=
  window_iff_site s h1 hs p hp depth k x t ht y

example : ClockMarginals s t (X.read μ s h1) := X.read_marginal μ s h1 hs hX

example : HasSum (fun i => ∑ a, ∑ b, terminalMoment x (X.read μ s h1 i a b))
    (μ (X.gap x)).toReal := X.sum_gap μ s h1 x

example : Window p depth k x t (μ (X.gap x)).toReal := X.window μ s h1 hs x hX hp

example (g : ℝ → ℝ) : UniformMark.Input d J h β g ↔ SiteClockInput d J h β g :=
  input_iff_siteClock d J h β g

example (g : ℝ → ℝ) : UniformMark.Input d J h β g ↔ ∀ y, 0 ≤ y → g y = uInfinity d J h β y :=
  input_iff_limit hd J h β hJ hβ g

example : UniformMark.Input d J h β (uInfinity d J h β) := exists_limit hd J h β hJ hβ

example : UniformMark.Input d J h β (fun y => (μ {ω | C y ω true ≠ C y ω false}).toReal) :=
  external_input μ d J h β C hC

example : μ {ω | C t ω true ≠ C t ω false} = ENNReal.ofReal (uInfinity d J h β t) :=
  external_probability μ d J h β C hC hd hJ hβ t ht

example (S : ClockGrid.Schedule d J h β) (y : ClockPast.Span) :
    ∃ Q : Cubes d, CompatibleCubes d J h β y.val (uInfinity d J h β y.val) (rebin d J h β Q) ∧
      ∀ R, Marginal y.val (Q R) ∧ Legal (torusProb J h β) (torusDepth (clockCentre d R)) (R+1) (Q R) ∧
      HasSum (terminal (clockCentre d R) (Q R)) (uInfinity d J h β y.val) ∧
      ∀ z, MeasurableSet {w | S.cube R w y = z} ∧
        ClockGrid.seedLaw {w | S.cube R w y = z} = ENNReal.ofReal (clockJointMass _ (rebin d J h β Q R) z) :=
  cube_lift S hd hJ hβ y
end


section
variable {d L : ℕ} (J h β ε ν κ T b δ t : ℝ) (i j : TorusSite d L)
    (hl : 3 ≤ L) (hd : 1 ≤ d) (hj : 0 < J) (ht : 0 ≤ t)
    (ext : MRSCTFinite)

example : ∃ ρ : Block (Bool × Spin (TorusSite d L)), IsState ρ ∧ ρ * ρ = ρ ∧
    ∀ s : ℝ, 0 ≤ s →
      let D := flowLinear (torusSiteGen J h 0 0 i) s - zeroBathLimit J h i
      traceNorm (amp Bool D ρ) = diamondSize D := zeroBath_one_qubit J h i

example (z : TorusSite 1 3) :
    ∃ ρ : Block (Bool × Spin (TorusSite 1 3)), IsState ρ ∧ ρ * ρ = ρ ∧
    ∀ s : ℝ, 0 ≤ s →
      let D := flowLinear (torusSiteGen J h 0 0 z) s - zeroBathLimit J h z
      traceNorm (amp Bool D ρ) = diamondSize D := zeroBath_one_qubit J h z

example (hne : j ≠ i) (hfree : j ∉ torusNbr i) :
    zeroBathPlain J h i := zeroBath_spectator J h i j hne (Or.inr hfree)

example (hne : j ≠ i) :
    zeroBathPlain 0 h i := zeroBath_spectator 0 h i j hne (Or.inl rfl)

example (hx : 4 ≤ L) : zeroBathPlain J h i :=
  zeroBath_no_extra J h i hd hl (Or.inr (Or.inl (by omega)))

example (hx : 2 ≤ d) : zeroBathPlain J h i :=
  zeroBath_no_extra J h i hd hl (Or.inl (by omega))

example (z : TorusSite 1 3) : zeroBathPlain 0 h z :=
  zeroBath_no_extra 0 h z le_rfl le_rfl (Or.inr (Or.inr rfl))

example (hx : 2 ≤ d) : 2*d+1 < L^d :=
  torus_has_space hd hl (Or.inl (by omega))

example (hx : 2 ≤ d) :
    traceSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) =
      2*Real.exp (-t/2) - (2*Real.exp (-t/2)-Real.exp (-t/2)^2)/(↑(2*(2*d+1)) : ℝ) :=
  zeroBath_torus_trace_exact J h i hd hl hj (Or.inl (by omega)) t ht

example (z : TorusSite 1 4) :
    let D := flowLinear (torusSiteGen J h 0 0 z) t - zeroBathLimit J h z
    traceSize D = diamondSize D :=
  zeroBath_plain_trace J h z (zeroBath_plain_of_card J h z (by decide) (by decide)) t ht

example (hT : 0 < T) (hb : 0 ≤ b) (hδ : 0 < δ) (hs : b*T ≤ 1/2-δ) :
    8 * volterraFactor T b ≤ 8 * Real.exp (1/4) / δ :=
  (volterra_uniform T b δ hT hb hδ hs).2.1

example (hT : 0 < T) (hb : 0 ≤ b) (hδ : 0 < δ) (hs : b*T ≤ 1/2-δ) :
    δ/(2*T) ≤ (1/2-b*T)/(2*T) := (volterra_uniform T b δ hT hb hδ hs).2.2

example : MRSCTFinite → MRSCTInput := MRSCTFinite.uniform

example (k : ℕ) :
    0 < coverMargin d k J h β ε ν ↔ coverOptCriterion d k J h β ε ν :=
  coverMargin_pos d k J h β ε ν

example (k : ℕ) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : coverCriterion d k J h β ε ν) :
    CoverMixing d k J h β ε ν := appendix_A2 J h hj ext.uniform d k β ε ν hb he hn hc

example (k : ℕ) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : coverOptCriterion d k J h β ε ν) :
    0 < coverMargin d k J h β ε ν / (2*coverOptTime d) :=
  (appendix_opt_explicit ext d k J h β ε ν hj hb he hn hc).2.1
end


section
variable {d : ℕ} (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

example : (GapRelaxation (uInfinity d J h β) ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
    (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ) ∧
    (FixedRangeMixing d J h β κ ↔ StableForAllBudgets d J h β κ) :=
  let hq := finite_volume_equivalences J h β κ hd hJ.le hb hk
  ⟨hq.1,hq.2,fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩

example (hs : 2 ≤ d → MSWInput d (βc * J)) :
    HasPolyTime d (gibbsHalfTime d J h β κ) → IsingRegion d h β βc :=
  rapid_requires_region hd J h β βc κ hJ.le hb hk hs

example (hw : MOWeakInput d) (hz : MOSubcriticalInput d J βc) (hc : CDRInput d) :
    IsingRegion d h β βc → FixedRangeMixing d J h β κ :=
  fun hr => (fixed_range_iff_weighted J h β κ hd hJ.le hb hk).mpr
    (stability_of_ising_region hd J h β βc κ hJ hb hk hc hw hz hr)

example : FixedRangeMixing d J h 0 κ :=
  let hq := finite_volume_equivalences J h 0 κ hd hJ.le le_rfl hk
  (hq.1.trans hq.2).mp (zero_beta_relaxation hd J h hJ.le)

example : FixedRangeMixing 1 J 0 β κ :=
  let hq := finite_volume_equivalences J 0 β κ (d := 1) one_pos hJ.le hb hk
  (hq.1.trans hq.2).mp (chain_relaxation J β hJ.le hb)

example (hh : h ≠ 0) (hp : 0 < β) (hw : MOWeakInput d) (hc : CDRInput d) :
    FixedRangeMixing d J h β κ :=
  let hq := finite_volume_equivalences J h β κ hd hJ.le hp.le hk
  (hq.1.trans hq.2).mp (nonzero_field_relaxation hd J h β hJ hh hp hc hw)

example (hd₂ : 2 ≤ d) (hp : 0 < β) (hc : β < βc) (hz : MOSubcriticalInput d J βc) :
    FixedRangeMixing d J 0 β κ :=
  let hq := finite_volume_equivalences J 0 β κ (d := d) (by omega) hJ.le hp.le hk
  (hq.1.trans hq.2).mp (subcritical_zero_relaxation hd₂ J β βc hJ hp hc hz)

example : AllRegionDecay d J h 0 κ := zero_beta_82 J h κ hJ hk d

example (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) (g : ℝ → ℝ)
    (ht : FullTorusCharacterization d J h β βc κ g) :
    @Weighted.FullTorusCharacterization p ⟨p,rfl,hp,hp'⟩ d J h β βc κ g :=
  let _ : Weighted.Bath p := ⟨p,rfl,hp,hp'⟩
  (Weighted.corollary_65 hd J h β κ p hJ hb hk hp hp' ha).main βc g ht

example (hs : 2 ≤ d → MSWInput d (βc * J)) :
    FixedRangeMixing d J h β κ → IsingRegion d h β βc :=
  fixed_range_requires_region hd J h β βc κ hJ.le hb hk hs
end


section
variable {d : ℕ} (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hs : 2 ≤ d → h = 0 → βc ≤ β → SparseGapUpper d (β*J))

example (H : MSWInput d (βc*J)) (hcrit : βc ≤ β) : SparseGapUpper d (β*J) :=
  H.sparse (mul_le_mul_of_nonneg_right hcrit hJ.le)

example (C : ℝ) (hC : 0 < C)
    (hf : ∃ᶠ L : ℕ in Filter.atTop, mswSpectralGap d L (β*J) ≤ C * (Real.log L / L)^2) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 β κ) :=
  sparse_gap_no_poly J β κ hJ.le hb hk ⟨C,hC,hf⟩

example : HasPolyTime d (gibbsHalfTime d J h β κ) → IsingRegion d h β βc :=
  point_rapid_requires_region hd J h β βc κ hJ.le hb hk hs

example (hp : 0 < β) (hh : h ≠ 0) : MOWeakMixing d J h β :=
  point_weak_mixing J h β (hc hp hh)

example (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  point_full_torus hd J h β βc hJ hb hc hm hz κ hk hs

example (hs₀ : 2 ≤ d → MSWInput d (βc*J)) (hc₀ : CDRInput d)
    (hw : MOWeakInput d) (hz : MOSubcriticalInput d J βc) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  point_full_torus hd J h β βc hJ hb
    (fun hp hh => hc₀.point (mul_pos hp hJ) (abs_pos.mpr (mul_ne_zero hp.ne' hh)))
    (fun hp hh => hw J h β hJ hh hp)
    (fun hd₂ _ hp hcrit => hz hd₂ hJ β hp hcrit)
    κ hk (fun hd₂ _ hcrit => (hs₀ hd₂).sparse (mul_le_mul_of_nonneg_right hcrit hJ.le))

example (m : Bool → ℝ → ℝ)
    (hg : MarkedClockInput d J h β (fun t => (m true t - m false t)/2))
    (mw : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β → MeanRelaxation m)
    (mz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β → MeanRelaxation m) :
    FullTorusCharacterization d J h β βc κ (halfContrast m) :=
  point_marked_full hd J h β βc κ hJ hb hk hc hs m hg mw mz

example (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hg : MarkedClockInput d J h β (halfContrast (fun a => M (fun _ => a))))
    (mw : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      UniformSpinEstimate M)
    (mz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      UniformSpinEstimate M) :
    FullTorusCharacterization d J h β βc κ (halfContrast (fun a => M (fun _ => a))) :=
  point_full_of_process hd J h β βc κ hJ hb hk hc hs M hg mw mz
end

