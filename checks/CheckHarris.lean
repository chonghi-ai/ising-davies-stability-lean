import AuditClockComplete
import AuditClockGap
import AuditClockPair
import AuditClockRight
import AuditClockFull
import EventKey
import EventRead
import EventProject
import EventPath
import EventJoint
import RefreshCell
import RefreshNoise
import EventSample
import EventTransfer
import RefreshObserve
import RefreshBox
import RefreshValid
import RefreshExternal
import TriExpect
import TriPair
import TriForce
import TriSupport
import TriObstruction
import TriCompact
import TriSite
import TriAncilla
import TriDimension
import EventOffset
import EventFibre
import EventWindow
import EventPoisson
import RefreshTest
import RefreshRich
import TriSharp
import RefreshCuts

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.UniformMark.redraw
#print IsingStability.Stopped.UniformMark.noise
#print IsingStability.Stopped.UniformMark.common
#print IsingStability.Stopped.UniformMark.sampler
#print IsingStability.Stopped.UniformMark.observe
#print IsingStability.Stopped.UniformMark.Valid
#print IsingStability.Stopped.UniformMark.centre
#print IsingStability.Stopped.ClockGrid.RingKey
#print IsingStability.Stopped.ClockGrid.ringKey
#print IsingStability.Stopped.ClockGrid.Schedule.rawCube
#print IsingStability.Stopped.ClockGrid.Schedule.rawRings
#print IsingStability.Stopped.ClockGrid.JointClockTest
#print IsingStability.Stopped.ArbitrarilySmallGap
#print IsingStability.Stopped.Triangle.minDim
#print IsingStability.Stopped.Triangle.Attains
#check IsingStability.Stopped.ClockGrid.null_of_complement_mass
#check IsingStability.Stopped.ClockGrid.mass_total_event
#check IsingStability.Stopped.ClockGrid.mass_complement_event
#check IsingStability.Stopped.ClockGrid.HeatLaw.probability
#check IsingStability.Stopped.ClockGrid.HeatLaw.word_null
#check IsingStability.Stopped.ClockGrid.HeatLaw.shot_null
#check IsingStability.Stopped.ClockGrid.HeatLaw.joint_null
#check IsingStability.Stopped.arbitrary_gap_tail_iff
#check IsingStability.Stopped.SparseGapUpper.arbitrary
#check IsingStability.Stopped.exponent_comparison
#check IsingStability.Stopped.size_rate_le_gap
#check IsingStability.Stopped.polylog_uniform_gap
#check IsingStability.Stopped.gap_obstruction_region
#check IsingStability.Stopped.rate_free_full_torus
#check IsingStability.Stopped.ClockGrid.PoissonSlices.heat
#check IsingStability.Stopped.ClockGrid.HeatLaw.pair_law
#check IsingStability.Stopped.ClockGrid.ReadsLike.step
#check IsingStability.Stopped.ClockGrid.ReadsLike.rational_steps
#check IsingStability.Stopped.ClockGrid.HeatLaw.rational_clip
#check IsingStability.Stopped.ClockGrid.stable_clip
#check IsingStability.Stopped.ClockGrid.HeatLaw.flat
#check IsingStability.Stopped.ClockGrid.Schedule.close_events
#check IsingStability.Stopped.ClockGrid.ReadsLike.returns
#check IsingStability.Stopped.ClockGrid.rightVersion_sides
#check IsingStability.Stopped.ClockGrid.rightVersion_local
#check IsingStability.Stopped.ClockGrid.HeatLaw.regular_version
#check IsingStability.Stopped.ClockGrid.Modification.heat
#check IsingStability.Stopped.ClockGrid.Modification.reads
#check IsingStability.Stopped.ClockGrid.Modification.joint
#check IsingStability.Stopped.ClockGrid.HeatLaw.empty_prefix
#check IsingStability.Stopped.ClockGrid.HeatLaw.all_cuts
#check IsingStability.Stopped.ClockGrid.CoherentPath.segment
#check IsingStability.Stopped.ClockGrid.CoherentPath.concat
#check IsingStability.Stopped.ClockGrid.CoherentPath.project
#check IsingStability.Stopped.ClockGrid.CoherentPath.variation
#check IsingStability.Stopped.ClockGrid.HeatLaw.regular_coherent
#check IsingStability.Stopped.ClockGrid.HeatLaw.regular_iff
#check IsingStability.Stopped.ClockGrid.latticeSite_injective
#check IsingStability.Stopped.ClockGrid.latticeSite_include
#check IsingStability.Stopped.ClockGrid.prevRings_lt
#check IsingStability.Stopped.ClockGrid.clockProfile_sum_rings
#check IsingStability.Stopped.ClockGrid.clockProfile_snoc
#check IsingStability.Stopped.ClockGrid.prevRings_snoc
#check IsingStability.Stopped.ClockGrid.prevRings_snoc_last
#check IsingStability.Stopped.ClockGrid.shiftedKey_zero
#check IsingStability.Stopped.ClockGrid.realWord_zero
#check IsingStability.Stopped.ClockGrid.realWord_empty
#check IsingStability.Stopped.ClockGrid.realWord_snoc
#check IsingStability.Stopped.ClockGrid.clockProfile_empty
#check IsingStability.Stopped.ClockGrid.clockProfile_append
#check IsingStability.Stopped.ClockGrid.clockProfile_clip
#check IsingStability.Stopped.ClockGrid.clockProfile_concat
#check IsingStability.Stopped.ClockGrid.retainWord_append
#check IsingStability.Stopped.ClockGrid.realWord_clip
#check IsingStability.Stopped.ClockGrid.realWord_concat
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_read
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_clip
#check IsingStability.Stopped.ClockGrid.Schedule.rawRings_refl
#check IsingStability.Stopped.ClockGrid.Schedule.rawRings_prefix
#check IsingStability.Stopped.ClockGrid.Schedule.rawRings_glue
#check IsingStability.Stopped.ClockGrid.Schedule.rawRings_clip
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_right
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_left
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_variation
#check IsingStability.Stopped.ClockGrid.rightEvent_joint
#check IsingStability.Stopped.ClockGrid.Schedule.cube_joint_event
#check IsingStability.Stopped.ClockGrid.Schedule.cube_joint_atom
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_joint
#check IsingStability.Stopped.UniformMark.lower_nonneg
#check IsingStability.Stopped.UniformMark.redraw_measurable
#check IsingStability.Stopped.UniformMark.redraw_bin
#check IsingStability.Stopped.UniformMark.redraw_volume
#check IsingStability.Stopped.UniformMark.common_rectangle
#check IsingStability.Stopped.UniformMark.common_first
#check IsingStability.Stopped.UniformMark.common_ae
#check IsingStability.Stopped.UniformMark.noise_box
#check IsingStability.Stopped.UniformMark.raw_marks_measurable
#check IsingStability.Stopped.UniformMark.noise_marked
#check IsingStability.Stopped.UniformMark.mix_cells
#check IsingStability.Stopped.ClockGrid.fill_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.rawCube_fill
#check IsingStability.Stopped.ClockGrid.Schedule.rawEvent_joint
#check IsingStability.Stopped.ClockGrid.Schedule.rawEvent_measurable
#check IsingStability.Stopped.ClockGrid.HeatLaw.raw_formula
#check IsingStability.Stopped.ClockGrid.HeatLaw.raw_transfer
#check IsingStability.Stopped.ClockGrid.Schedule.raw_transfer
#check IsingStability.Stopped.ClockGrid.HeatLaw.raw_indistinguishable
#check IsingStability.Stopped.UniformMark.sites_exact
#check IsingStability.Stopped.UniformMark.marks_exact
#check IsingStability.Stopped.UniformMark.markArray_measurable
#check IsingStability.Stopped.UniformMark.shot_event
#check IsingStability.Stopped.UniformMark.noise_event
#check IsingStability.Stopped.UniformMark.observe_read
#check IsingStability.Stopped.UniformMark.record_atom
#check IsingStability.Stopped.UniformMark.fixed_read_iff
#check IsingStability.Stopped.UniformMark.observe_box
#check IsingStability.Stopped.UniformMark.observe_word
#check IsingStability.Stopped.UniformMark.observe_order
#check IsingStability.Stopped.UniformMark.clean_weight
#check IsingStability.Stopped.UniformMark.clean_rebin
#check IsingStability.Stopped.UniformMark.clean_seed
#check IsingStability.Stopped.UniformMark.valid_all
#check IsingStability.Stopped.UniformMark.sample
#check IsingStability.Stopped.UniformMark.centre_read
#check IsingStability.Stopped.UniformMark.internal_external
#check IsingStability.Stopped.UniformMark.centre_probability
#check IsingStability.Stopped.UniformMark.lemma61_common
#check IsingStability.Stopped.UniformMark.cor62_common
#check IsingStability.Stopped.UniformMark.common_exists
#check IsingStability.Stopped.Triangle.mass_norm
#check IsingStability.Stopped.Triangle.test_neg
#check IsingStability.Stopped.Triangle.test_le
#check IsingStability.Stopped.Triangle.test_eq
#check IsingStability.Stopped.Triangle.sat_neg
#check IsingStability.Stopped.Triangle.pos_test
#check IsingStability.Stopped.Triangle.turn_gram
#check IsingStability.Stopped.Triangle.delta_neg
#check IsingStability.Stopped.Triangle.turn_trace
#check IsingStability.Stopped.Triangle.turn_pair
#check IsingStability.Stopped.Triangle.delta_pair
#check IsingStability.Stopped.Triangle.cen_mass
#check IsingStability.Stopped.Triangle.rot_mass
#check IsingStability.Stopped.Triangle.delta_test
#check IsingStability.Stopped.Triangle.force
#check IsingStability.Stopped.Triangle.force_signed
#check IsingStability.Stopped.Triangle.cen_eq
#check IsingStability.Stopped.Triangle.Saturates.push
#check IsingStability.Stopped.Triangle.Saturates.nonzero
#check IsingStability.Stopped.Triangle.pair_slice
#check IsingStability.Stopped.Triangle.rigid_slice
#check IsingStability.Stopped.Triangle.lift_delta
#check IsingStability.Stopped.Triangle.singleton_impossible
#check IsingStability.Stopped.Triangle.strict_norm
#check IsingStability.Stopped.Triangle.strict_dual
#check IsingStability.Stopped.Triangle.strict_trace
#check IsingStability.Stopped.Triangle.delta_site
#check IsingStability.Stopped.Triangle.extremal_singleton
#check IsingStability.Stopped.Triangle.strict_of_singleton
#check IsingStability.Stopped.Triangle.triangle_cover
#check IsingStability.Stopped.Triangle.strict_all
#check IsingStability.Stopped.Triangle.strict_size
#check IsingStability.Stopped.Triangle.strict_ball
#check IsingStability.Stopped.Triangle.plain_iff
#check IsingStability.Stopped.Triangle.all_times_iff
#check IsingStability.Stopped.Triangle.two_tags
#check IsingStability.Stopped.Triangle.too_small
#check IsingStability.Stopped.Triangle.diamond_pos
#check IsingStability.Stopped.Triangle.pure_attains
#check IsingStability.Stopped.Triangle.one_tag
#check IsingStability.Stopped.Triangle.dim_lower
#check IsingStability.Stopped.Triangle.dim_upper
#check IsingStability.Stopped.Triangle.attains_iff
#check IsingStability.Stopped.Triangle.pure_iff
#check IsingStability.Stopped.Triangle.least_dim
#check IsingStability.Stopped.ClockGrid.prevRings_bound
#check IsingStability.Stopped.ClockGrid.shiftedKey_injective
#check IsingStability.Stopped.ClockGrid.Schedule.offset_clip
#check IsingStability.Stopped.ClockGrid.Schedule.offset_add
#check IsingStability.Stopped.ClockGrid.Schedule.offset_le
#check IsingStability.Stopped.ClockGrid.Schedule.before_key
#check IsingStability.Stopped.ClockGrid.Schedule.interval_keys
#check IsingStability.Stopped.ClockGrid.tape_fibre
#check IsingStability.Stopped.ClockGrid.Schedule.offsets_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.intervalNoise_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.intervalNoise_mass
#check IsingStability.Stopped.ClockGrid.orderedBox_iff
#check IsingStability.Stopped.ClockGrid.Schedule.fixedRaw_mass
#check IsingStability.Stopped.ClockGrid.Schedule.intervalBoxes_split
#check IsingStability.Stopped.ClockGrid.Schedule.raw_poisson
#check IsingStability.Stopped.ClockGrid.JointClockTest.symm
#check IsingStability.Stopped.ClockGrid.HeatLaw.test_screen
#check IsingStability.Stopped.ClockGrid.JointClockTest.le
#check IsingStability.Stopped.ClockGrid.JointClockTest.spins
#check IsingStability.Stopped.ClockGrid.HeatLaw.marked_sum
#check IsingStability.Stopped.ClockGrid.HeatLaw.marked_transfer
#check IsingStability.Stopped.Triangle.below_threshold
#check IsingStability.Stopped.Triangle.size_of_attains
#check IsingStability.Stopped.Triangle.amp_iff
#check IsingStability.Stopped.Triangle.qubit_minimal
#check IsingStability.Stopped.ClockGrid.Schedule.fixedRaw_at
#check IsingStability.Stopped.ClockGrid.Schedule.intervalBoxes_at

section
open MeasureTheory IsingStability.Stopped.UniformMark IsingStability.Stopped.ClockGrid
open IsingStability.Stopped.ClockPast
open scoped ENNReal
variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)
variable {d R n : ℕ} {J h β : ℝ}
variable (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Span)
example (m : ↥s) (v : Mark) (hm : 0 < Midpoint.mass s m.val) :
    bin s h1 (redraw s hs m v) = m := redraw_bin s h1 hs m v hm
example (m : ↥s) (E : Set Mark) :
    ENNReal.ofReal (Midpoint.mass s m.val) * unitLaw ((redraw s hs m) ⁻¹' E) =
    unitLaw (E ∩ {u | bin s h1 u = m}) := redraw_volume s h1 hs m E
example (m : ↥s) (hm : Midpoint.mass s m.val = 0) (E : Set Mark) :
    unitLaw (E ∩ {u | bin s h1 u = m}) = 0 := by rw [← redraw_volume s h1 hs, hm]; simp
example (f : Fin n ↪ RingKey d) (E : Fin n → Set Mark) (he : ∀ i, MeasurableSet (E i)) :
    noise d {v | ∀ i, v (f i) ∈ E i} = ∏ i, unitLaw (E i) := noise_box f E he
example : IsProbabilityMeasure (common d) := inferInstance
example (u : Fin n → ClockCube d R) (E : Fin n → Set Mark) (he : ∀ i, MeasurableSet (E i)) :
    let X := observe S hd R x
    common d (X.word n u ∩ {ω | X.marks n ω ∈ Set.univ.pi E}) =
      ENNReal.ofReal (orderedClockMass (ClockCube d R) x.val n) * ∏ i, unitLaw (E i) :=
  observe_box S hd R x hJ hb u E he
example : ∀ᵐ ω ∂common d, ∀ R x, Valid S ω R x := valid_all S hd hJ hb
example : (observe S hd R x).Sample (common d) (torusProb J h β)
    (torusDepth (clockCentre d R)) (R+1) x.val := sample S hd hJ hb R x
example : External (common d) d J h β (centre S) := internal_external S hd hJ hb
example (t : ℝ) (ht : 0 ≤ t) :
    common d {ω | centre S t ω true ≠ centre S t ω false} = ENNReal.ofReal (uInfinity d J h β t) :=
  centre_probability S hd hJ hb t ht
example (t : ℝ) (ht : 0 ≤ t) (hR : 1 ≤ R) (L : ℕ) (hL : 2*R+3 ≤ L) :
    |uTorus d L (by omega) J h β t - disagreement (common d) (centre S) t| ≤ speedTheta d R t :=
  (lemma61_common S hd hJ hb t ht R hR L hL).1
example (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (sideGap d J h β t) atTop (𝓝 (disagreement (common d) (centre S) t)) :=
  (lemma61_common S hd hJ hb t ht 1 le_rfl 5 le_rfl).2
example (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation (disagreement (common d) (centre S)) ↔ StableForAllBudgets d J h β κ :=
  (cor62_common S hd hJ hb κ hk).1
example (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation (disagreement (common d) (centre S)) ↔ FixedRangeMixing d J h β κ :=
  (cor62_common S hd hJ hb κ hk).2
example : ∃ T : Schedule d J h β, External (common d) d J h β (centre T) := by
  obtain ⟨T,hT,_⟩ := common_exists (h := h) hd hJ hb
  exact ⟨T,hT⟩
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I] {Y : Type} [MeasurableSpace Y]
example (r : I → ℕ) (y : I → Span) (hp : HeatLaw μ P) (hq : HeatLaw ν Q)
    (M : Ω → Y) (N : Ω' → Y) (hm : Measurable M) (hn : Measurable N)
    (ht : ∀ C : Set Y, MeasurableSet C → JointClockTest μ P (M ⁻¹' C) ν Q (N ⁻¹' C) y)
    (E : Readings d J h β r → Set Y) (he : ∀ z, MeasurableSet (E z)) :
    μ {ω | M ω ∈ E (readings P r y ω)} = ν {ω | N ω ∈ E (readings Q r y ω)} :=
  hp.marked_transfer r y hq hd M N hm hn ht E he
end


section
open MeasureTheory IsingStability.Stopped.UniformMark IsingStability.Stopped.ClockGrid
open IsingStability.Stopped.ClockPast
variable {d : ℕ} {J h β : ℝ} (S : Schedule d J h β) (hd : 0 < d)
    {I : Type} [Fintype I] {N : I → ℕ} (r : I → ℕ)
    (u : ∀ i, Fin (N i) → ClockCube d (r i)) (E : ∀ i, Fin (N i) → Set Mark)
    (hE : ∀ i j, MeasurableSet (E i j))
example (a b : Space d → I → Span) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | ω ∈ S.intervalBoxes r (a ω) (b ω) u E} :=
  S.intervalBoxes_at hd ha hb measurable_id r u E hE
example : MeasurableSet {p : (I → Span) × (I → Span) × Space d |
    p.2.2 ∈ S.intervalBoxes r p.1 p.2.1 u E} :=
  S.intervalBoxes_at hd measurable_fst measurable_snd.fst measurable_snd.snd r u E hE
end


section
open MeasureTheory Filter Topology IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} {J h β : ℝ}
    {P : Paths Ω d J h β} {S : Schedule d J h β}
    (hp : HeatLaw μ P) (hw : PoissonSlices μ P) (hs : ReadsLike μ P S)
    (hr : RightLocal μ P) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

example : IsProbabilityMeasure μ := hp.probability

example (R : ℕ) (x : Span) (F : Record d J h β R → Prop) :
    NullMeasurableSet {t | F (P R t x).1} μ := hp.word_null R x F

example {I : Type} [Fintype I] (r : I → ℕ) (x : I → Span)
    (F : (∀ i, Shot d J h β (r i)) → Prop) :
    NullMeasurableSet {t | F (fun i => P (r i) t (x i))} μ :=
  hp.joint_null hd r x F

example (hl : ∀ U x, ∀ᵐ t ∂μ, followsHeat (P U t x))
    (hc : ∀ {R U} (hr : R ≤ U) (x : Span), ∀ᵐ t ∂μ,
      P R t x = clipAtom _ (clockInclude d hr) (P U t x)) : HeatLaw μ P :=
  hw.heat hd hJ hb hl hc

example : ReadsLike μ P S := hp.pair_law hw hd hJ hb S

example : ∀ᵐ t ∂μ, ∀ R, flatGrid P t R := hp.flat hs

example : ∀ᵐ t ∂μ, CoherentPath P t := hp.all_cuts hs hr

example : ∀ᵐ t ∂μ, CoherentPath (rightVersion P) t :=
  hp.regular_coherent hs hd

example : Modification μ P (rightVersion P) := hp.regular_version hs hd

example : HeatLaw μ (rightVersion P) := (hp.regular_version hs hd).heat hp

example : RightLocal μ P ↔ ∀ᵐ t ∂μ, ∀ R x, P R t x = rightVersion P R t x :=
  hp.regular_iff hs hd

example {I : Type} [Countable I] (r : I → ℕ) (x : I → Span)
    (F : (∀ i, Shot d J h β (r i)) → Prop) :
    {t | F (fun i => P (r i) t (x i))} =ᵐ[μ] {t | F (fun i => rightVersion P (r i) t (x i))} :=
  (hp.regular_version hs hd).joint r x F

example {t : Ω} (hc : CoherentPath P t) (R : ℕ) {a b c : Span} (hab : a ≤ b) (hbc : b ≤ c) :
    clockConcat _ (cutWord P R t a b) (cutWord P R t b c) = cutWord P R t a c :=
  hc.concat R hab hbc

example {t : Ω} (hc : CoherentPath P t) {R U : ℕ} (hRU : R ≤ U) {a b : Span} (hab : a ≤ b) :
    clockClip _ (clockInclude d hRU) (cutWord P U t a b) = cutWord P R t a b :=
  hc.project hRU hab

example {t : Ω} (hc : CoherentPath P t) (R : ℕ) (T : Span) {n : ℕ}
    (u : ℕ → Span) (hu : ∀ i, i < n → u i ≤ u (i+1))
    (hm : ∀ i, i < n → P R t (u i) ≠ P R t (u (i+1))) (ht : u n ≤ T) :
    n ≤ (P (Schedule.wide d R) t T).1.1 :=
  hc.variation R T u hu hm ht

example {K : ℝ} (h : SparseGapUpper d K) : ArbitrarilySmallGap d K := h.arbitrary

example : ArbitrarilySmallGap d (β*J) ↔
    ∀ ε : ℝ, 0 < ε → ∃ᶠ L : ℕ in atTop, mswSpectralGap d L (β*J) < ε :=
  arbitrary_gap_tail_iff d J β

example (κ : ℝ) (hk : 0 ≤ κ) (ht : HasPolyTime d (gibbsHalfTime d J 0 β κ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 3 ≤ L → c ≤ mswSpectralGap d L (β*J) :=
  polylog_uniform_gap hd J β κ hJ hb hk ht

example (βc κ : ℝ) (hk : 0 ≤ κ)
    (hg : 2 ≤ d → h = 0 → βc ≤ β → ArbitrarilySmallGap d (β*J))
    (ht : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc :=
  gap_obstruction_region hd J h β βc κ hJ hb hk hg ht
end


section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.UniformMark MeasureTheory
open scoped ENNReal
variable {d R U n : ℕ} {J h β : ℝ} {s : Finset ℝ}
    (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (u : Fin n → ClockCube d R) (m : Fin n → ↥s) (i : Fin n)
    (f : RingKey d → ↥s → Mark) (z : SiteOffsets d R)
    (F : RingKey d → ↥(clockBins d J h β) → Mark) (t : Seed) (a b c : Span)
    (hab : a ≤ b) (hbc : b ≤ c) (hr : R ≤ U)

example : latticeSite (clockInclude d hr (u i)) = latticeSite (u i) :=
  latticeSite_include hr (u i)

example : Function.Injective (ringKey u) := (ringKey u).injective

example : prevRings u i < clockProfile u (u i) := prevRings_bound u i

example : Function.Injective (shiftedKey z u) := shiftedKey_injective z u

example : realWord f 0 ⟨n,u,m⟩ =
    List.ofFn fun j => (u j,ringKey u j,m j,readMarks f u m j) :=
  realWord_zero f u m

example (w v : ClockRecord (ClockCube d R) s) : realWord f z (clockConcat s w v) =
    realWord f z w ++ realWord f (z + clockProfile w.2.1) v :=
  realWord_concat f z w v

example (o : SiteOffsets d U) (w : ClockRecord (ClockCube d U) s) :
    retainWord hr (realWord f o w) =
      realWord f (o ∘ clockInclude d hr) (clockClip s (clockInclude d hr) w) :=
  realWord_clip f hr o w

example : S.rawCube F R t a =
    (retainWord hr (S.rawCube F U t a).1, fun j => (S.rawCube F U t a).2 j ∘ clockInclude d hr) :=
  S.rawCube_clip F hr t a

example : S.rawRings F R a a t = [] := S.rawRings_refl F R a t

example : (S.rawCube F R t a).1 ++ S.rawRings F R a b t = (S.rawCube F R t b).1 :=
  S.rawRings_prefix F R hab t

example : S.rawRings F R a b t ++ S.rawRings F R b c t = S.rawRings F R a c t :=
  S.rawRings_glue F R hab hbc t

example : retainWord hr (S.rawRings F U a b t) = S.rawRings F R a b t :=
  S.rawRings_clip F hr hab t

example : ∃ r, a.val < r ∧ ∀ y : Span, a.val ≤ y.val → y.val < r →
    S.rawCube F R t y = S.rawCube F R t a := S.rawCube_right F R t a

example (ha : 0 < a.val) :
    ∃ (y : RealShot d R J h β) (l : ℝ), 0 ≤ l ∧ l < a.val ∧
      ∀ x : Span, l < x.val → x.val < a.val → S.rawCube F R t x = y :=
  S.rawCube_left F R t a ha

example (q : ℕ → Span) (hu : ∀ i, i < n → (q i).val ≤ (q (i+1)).val)
    (hm : ∀ i, i < n → S.rawCube F R t (q i) ≠ S.rawCube F R t (q (i+1)))
    (ht : (q n).val ≤ c.val) :
    n ≤ (S.cube (Schedule.wide d R) t c).1.1 :=
  S.rawCube_variation F R t c q hu hm ht

example (v : Shot d J h β R) : MeasurableSet {p : Span × Seed | S.cube R p.2 p.1 = v} :=
  S.cube_joint_atom hd R v

variable {I : Type} [Fintype I] (r : I → ℕ) (x : I → Span)
    (G : RawTest d J h β r) (hG : ∀ z, MeasurableSet (G z))
    {l q : I → Span} (hl : ∀ i, l i ≤ q i) (hs : Separated l q Finset.univ)

example : MeasurableSet {p : (I → Span) × Space d | p.2 ∈ rawEvent S.cube p.1 G} :=
  S.rawEvent_joint hd G hG

example : MeasurableSet (rawEvent S.cube x G) :=
  S.rawEvent_measurable hd x G hG

example (w : ∀ i, Record d J h β (r i)) (hw : ∀ i, S.rings (r i) (l i) (q i) t = w i) :
    Function.Injective (fun p : Σ i, Fin (w i).1 =>
      shiftedKey (S.offset (r p.1) t (l p.1)) (w p.1).2.1 p.2) :=
  S.interval_keys hl hs w t hw

example (N : I → ℕ) (sites : ∀ i, Fin (N i) → ClockCube d (r i))
    (E : ∀ i, Fin (N i) → Set Mark) (hE : ∀ i j, MeasurableSet (E i j)) :
    MeasurableSet (S.intervalBoxes r l q sites E) ∧
      common d (S.intervalBoxes r l q sites E) =
        ∏ i, ENNReal.ofReal (orderedClockMass (ClockCube d (r i)) ((q i).val-(l i).val) (N i)) *
          ∏ j, unitLaw (E i j) :=
  S.raw_poisson hd hl hs r sites E hE

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P T : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (hw : PoissonSlices μ P)

example : NullMeasurableSet (rawEvent P x G) (μ.prod (noise d)) :=
  (hp.raw_formula hd x G hG).1

example (he : SameClocks μ P ν Q) :
    (μ.prod (noise d)) (rawEvent P x G) = (ν.prod (noise d)) (rawEvent Q x G) :=
  hp.raw_transfer hq hd he x G hG

example : (μ.prod (noise d)) (rawEvent P x G) = common d (rawEvent S.cube x G) :=
  S.raw_transfer hd hJ hb hp hw x G hG

example (ht : HeatLaw μ T) (hlp : RightLocal μ P) (hlt : RightLocal μ T)
    (he : ∀ U q, ∀ᵐ t ∂μ, (P U t (asSpan q)).1 = (T U t (asSpan q)).1) :
    ∀ᵐ t ∂μ, ∀ (g : RingKey d → ↥(clockBins d J h β) → Mark) R x,
      (realWord g 0 (P R t x).1,(P R t x).2) = (realWord g 0 (T R t x).1,(T R t x).2) :=
  hp.raw_indistinguishable ht hd hlp hlt he
end


section
open IsingStability.Stopped.Triangle
open scoped Matrix.Norms.L2Operator
variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L) (j : TorusSite 1 3)
    (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : J ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (A : Type) [Fintype A] [DecidableEq A]

example : ∀ σ, zeroBathLabel J h j σ = zeroBathLabel J h j (fun _ => true) →
    σ = fun _ => true :=
  extremal_singleton J h j hJ (triangle_cover j)

example : ∃ C : ℝ, 0 ≤ C ∧ C < diamondSize (errorMap J h j t) ∧
    ∀ M, traceNorm (errorMap J h j t M) ≤ C * traceNorm M :=
  strict_all J h j hJ t ht

example (M : Block (Spin (TorusSite 1 3))) (hM : traceNorm M ≤ 1) :
    traceNorm ((flowLinear (torusSiteGen J h 0 0 j) t - zeroBathLimit J h j) M) <
      diamondSize (flowLinear (torusSiteGen J h 0 0 j) t - zeroBathLimit J h j) :=
  strict_ball J h j hJ t ht M hM

example : traceSize (errorMap J h j t) < diamondSize (errorMap J h j t) :=
  strict_size J h j hJ t ht

example (hjp : 0 < J) :
    let r := Real.exp (-t/2)
    traceSize (errorMap J h j t) < 2*r-(2*r-r^2)/6 := by
  have hu := strict_size J h j hjp.ne' t ht
  rw [errorMap,zeroBath_diamond_torus J h j le_rfl hjp t ht] at hu
  norm_num at hu
  exact hu

example : traceSize (errorMap J h i t) = diamondSize (errorMap J h i t) ↔
    d ≠ 1 ∨ L ≠ 3 ∨ J = 0 :=
  plain_iff J h i hd hl t ht

example : zeroBathPlain J h i ↔ d ≠ 1 ∨ L ≠ 3 ∨ J = 0 :=
  all_times_iff J h i hd hl

example : zeroBathPlain 0 h j :=
  (all_times_iff 0 h j le_rfl le_rfl).mpr (Or.inr (Or.inr rfl))

example : ∃ ρ : Block (Bool × Spin (TorusSite 1 3)), IsState ρ ∧ ρ * ρ = ρ ∧
    ∀ t : ℝ, 0 ≤ t →
      traceNorm (amp Bool (errorMap J h j t) ρ) = diamondSize (errorMap J h j t) :=
  two_tags J h j Bool (by simp)

example (hc : Fintype.card A ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ C < diamondSize (errorMap J h j t) ∧
      ∀ M, traceNorm (amp A (errorMap J h j t) M) ≤ C * traceNorm M :=
  too_small J h A j hJ hc t ht

example : Attains J h i A t ↔ minDim d L J ≤ Fintype.card A :=
  attains_iff J h i A hd hl t ht

example : PureForAll J h i A ↔ minDim d L J ≤ Fintype.card A :=
  pure_iff J h i A hd hl

example : IsLeast {n : ℕ | Attains J h i (Fin n) t} (minDim d L J) :=
  least_dim J h i hd hl t ht

example : IsLeast {n : ℕ | Attains J h j (Fin n) t} 2 :=
  (qubit_minimal J h A j hJ t ht).2.1

example : traceSize (ampGen A (errorMap J h i t)) = diamondSize (errorMap J h i t) ↔
    minDim d L J ≤ Fintype.card A :=
  amp_iff J h i A hd hl t ht

example : traceSize (ampGen A (errorMap J h j t)) = diamondSize (errorMap J h j t) ↔
    2 ≤ Fintype.card A :=
  (qubit_minimal J h A j hJ t ht).2.2.2
end

