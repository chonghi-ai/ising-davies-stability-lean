import Borel26Intensity
import Borel26Grid
import Borel26Strips
import Borel26Temporal
import Borel26Family
import Borel26Tend
import Exhaust26Boxes
import Exhaust26Limit
import Exhaust26Pass
import Free26Edges
import Free26Embed
import Free26Boundary
import Free26Growth
import Free26Coupling
import Free26Cube
import Free26Compare
import Free26Region
import Heat26Defs
import Heat26Event
import Heat26Harris
import Heat26Atom
import Heat26Project
import Heat26Solve
import Heat26Step
import Borel26Stable
import Borel26Bound
import Exhaust26Product
import Borel26Moment
import Borel26Mean
import Exhaust26Law
import Free26Infinite
import Heat26Continue
import Heat26Unique
import Heat26Order
import Heat26Variance
import Heat26Linear
import Reverse26Tests
import Reverse26Code
import Borel26Risk
import Reverse26Image
import Borel26Any
import Free26Shell
import Heat26Threshold
import Reverse26Factor
import Reverse26Law
import Reverse26Select
import Reverse26Stream
import Reverse26Decode
import Reverse26Distribution
import Reverse26Solve

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.ClockGrid.Schedule.intensity
#print IsingStability.Stopped.ClockGrid.Schedule.PoissonInput
#print IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.countLaw
#print IsingStability.Stopped.ClockGrid.Schedule.Harris
#print IsingStability.Stopped.ClockGrid.Schedule.ordered
#print IsingStability.Stopped.ClockGrid.Schedule.prefixes
#print IsingStability.Stopped.ClockGrid.Schedule.heatHistory
#print IsingStability.Stopped.ClockGrid.Schedule.spins
#print IsingStability.Stopped.ClockGrid.Schedule.SectionOn
#print IsingStability.Stopped.ClockGrid.Schedule.listTest
#print IsingStability.Stopped.ClockGrid.GoodPrefixes
#print IsingStability.Stopped.ClockGrid.solve
#print IsingStability.Stopped.Susc.Free.field
#print IsingStability.Stopped.Susc.Free.finiteCorr
#print IsingStability.Stopped.Susc.Free.G
#print IsingStability.Stopped.Susc.Free.Critical
#print IsingStability.Stopped.Susc.Free.Cut
#print IsingStability.Stopped.Susc.Free.flux
#check IsingStability.Stopped.ClockGrid.Schedule.cellBox_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.span_volume
#check IsingStability.Stopped.ClockGrid.Schedule.cylinder_intensity
#check IsingStability.Stopped.ClockGrid.Schedule.cellBox_finite
#check IsingStability.Stopped.ClockGrid.Schedule.covering_grid
#check IsingStability.Stopped.ClockGrid.Schedule.grid_cover
#check IsingStability.Stopped.ClockGrid.Schedule.common_cut
#check IsingStability.Stopped.ClockGrid.Schedule.onGrid_meas
#check IsingStability.Stopped.ClockGrid.Schedule.onGrid_disjoint
#check IsingStability.Stopped.ClockGrid.Schedule.grid_strips
#check IsingStability.Stopped.ClockGrid.Schedule.strips_intensity
#check IsingStability.Stopped.ClockGrid.Schedule.strips_atoms
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_meas
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_empty
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_compl
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_union
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_union_nat
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_borel
#check IsingStability.Stopped.ClockGrid.Schedule.temporal_finite
#check IsingStability.Stopped.ClockGrid.Schedule.isolate_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.isolate_disjoint
#check IsingStability.Stopped.ClockGrid.Schedule.isolate_eq
#check IsingStability.Stopped.ClockGrid.Schedule.isolate_iff
#check IsingStability.Stopped.ClockGrid.Schedule.isolate_cuts
#check IsingStability.Stopped.ClockGrid.Schedule.measure_eventually
#check IsingStability.Stopped.ClockGrid.Schedule.poisson_tendsto
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_mono
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_meas
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_cover
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_limit
#check IsingStability.Stopped.ClockGrid.Schedule.intensity_zero
#check IsingStability.Stopped.ClockGrid.Schedule.points_zero
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_nat
#check IsingStability.Stopped.ClockGrid.Schedule.nat_atom_limit
#check IsingStability.Stopped.ClockGrid.Schedule.exhaustion
#check IsingStability.Stopped.Susc.Free.field_twin
#check IsingStability.Stopped.Susc.Free.pair_nonneg
#check IsingStability.Stopped.Susc.Free.pair_le_one
#check IsingStability.Stopped.Susc.Free.pair_insert
#check IsingStability.Stopped.Susc.Free.pair_mono
#check IsingStability.Stopped.Susc.Free.restriction
#check IsingStability.Stopped.Susc.Free.pair_image
#check IsingStability.Stopped.Susc.Free.pair_subgraph
#check IsingStability.Stopped.Susc.Free.periodic_mem
#check IsingStability.Stopped.Susc.Free.periodic_field
#check IsingStability.Stopped.Susc.Free.periodic_pair
#check IsingStability.Stopped.Susc.Free.bonds_mem
#check IsingStability.Stopped.Susc.Free.finiteCorr_mem
#check IsingStability.Stopped.Susc.Free.finiteCorr_nonneg
#check IsingStability.Stopped.Susc.Free.finiteCorr_one
#check IsingStability.Stopped.Susc.Free.to_periodic
#check IsingStability.Stopped.Susc.Free.translated
#check IsingStability.Stopped.Susc.Free.finiteCorr_mono
#check IsingStability.Stopped.Susc.Free.bounded
#check IsingStability.Stopped.Susc.Free.finiteCorr_le
#check IsingStability.Stopped.Susc.Free.limit_nonneg
#check IsingStability.Stopped.Susc.Free.limit_translate_le
#check IsingStability.Stopped.Susc.Free.limit_translate
#check IsingStability.Stopped.Susc.Free.free_tendsto
#check IsingStability.Stopped.Susc.Free.twin_plus
#check IsingStability.Stopped.Susc.Free.strengthen
#check IsingStability.Stopped.Susc.Free.pair_coupling
#check IsingStability.Stopped.Susc.Free.finiteCorr_coupling
#check IsingStability.Stopped.Susc.Free.limit_coupling
#check IsingStability.Stopped.Susc.Free.nonsummable_mono
#check IsingStability.Stopped.Susc.Free.cube_mem
#check IsingStability.Stopped.Susc.Free.cubes_exhaust
#check IsingStability.Stopped.Susc.Free.in_cubes
#check IsingStability.Stopped.Susc.Free.cube_tendsto
#check IsingStability.Stopped.Susc.Free.place_val
#check IsingStability.Stopped.Susc.Free.place_inj
#check IsingStability.Stopped.Susc.Free.place_adj
#check IsingStability.Stopped.Susc.Free.cube_periodic
#check IsingStability.Stopped.Susc.Free.compare_all
#check IsingStability.Stopped.Susc.Free.dominates
#check IsingStability.Stopped.Susc.Free.nonsummable_static
#check IsingStability.Stopped.Susc.Free.order_static
#check IsingStability.Stopped.Susc.Free.nonsummable_gap
#check IsingStability.Stopped.Susc.Free.critical_static
#check IsingStability.Stopped.Susc.Free.critical_gap
#check IsingStability.Stopped.Susc.Free.critical_region
#check IsingStability.Stopped.Susc.Free.critical_torus
#check IsingStability.Stopped.Susc.Free.polylog_summable
#check IsingStability.Stopped.ClockGrid.GoodPrefixes.shielded
#check IsingStability.Stopped.ClockGrid.GoodPrefixes.word
#check IsingStability.Stopped.ClockGrid.Schedule.Good.prefixes
#check IsingStability.Stopped.ClockGrid.first_event
#check IsingStability.Stopped.ClockGrid.layer_event
#check IsingStability.Stopped.ClockGrid.solve_event
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris
#check IsingStability.Stopped.ClockGrid.Schedule.Good.singleton
#check IsingStability.Stopped.ClockGrid.Schedule.Good.empty
#check IsingStability.Stopped.ClockGrid.shield_trans
#check IsingStability.Stopped.ClockGrid.followsHeat.clip
#check IsingStability.Stopped.ClockGrid.Follows.clip
#check IsingStability.Stopped.ClockGrid.finiteShot_legal
#check IsingStability.Stopped.ClockGrid.finiteShot_prefix
#check IsingStability.Stopped.ClockGrid.GoodPrefixes.large
#check IsingStability.Stopped.ClockGrid.solve_legal
#check IsingStability.Stopped.ClockGrid.GoodPrefixes.coherent
#check IsingStability.Stopped.ClockGrid.GoodPrefixes.cones
#check IsingStability.Stopped.ClockGrid.GoodPrefixes.unique
#check IsingStability.Stopped.ClockGrid.Schedule.Good.solution
#check IsingStability.Stopped.ClockGrid.Schedule.Good.physical_step
#check IsingStability.Stopped.ClockGrid.Schedule.point_dirac_congr
#check IsingStability.Stopped.ClockGrid.Schedule.bounded_count_eventually
#check IsingStability.Stopped.ClockGrid.Schedule.counts_meas
#check IsingStability.Stopped.ClockGrid.Schedule.bounded_counts_tendsto
#check IsingStability.Stopped.ClockGrid.Schedule.bounded_intensity_tendsto
#check IsingStability.Stopped.ClockGrid.Schedule.box_cut_atoms
#check IsingStability.Stopped.ClockGrid.Schedule.box_isolate_atoms
#check IsingStability.Stopped.ClockGrid.Schedule.box_atoms
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.integer
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.product
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.count_integral
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.factorial_moment
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.mean_finite
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.mean
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.mean_measure
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.campbell
#check IsingStability.Stopped.ClockGrid.Schedule.borel_input
#check IsingStability.Stopped.ClockGrid.Schedule.borel_law
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.single_mass
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_small
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_grows
#check IsingStability.Stopped.ClockGrid.Schedule.trunc_mass_zero
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.infinite_mass
#check IsingStability.Stopped.ClockGrid.Schedule.points_infinite
#check IsingStability.Stopped.ClockGrid.Schedule.Good.continuation
#check IsingStability.Stopped.ClockGrid.Schedule.Good.coherent
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris_iff
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris_unique
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris_solved
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris_order
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris_indicator
#check IsingStability.Stopped.ClockGrid.Schedule.Good.harris_sides
#check IsingStability.Stopped.Susc.linear_mean
#check IsingStability.Stopped.Susc.linear_jump
#check IsingStability.Stopped.Susc.paired_variance
#check IsingStability.Stopped.Susc.site_variance
#check IsingStability.Stopped.Susc.linear_second
#check IsingStability.Stopped.Susc.linear_energy
#check IsingStability.Stopped.Susc.linear_bound
#check IsingStability.Stopped.Susc.corrected_block
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.disjoint_law
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.tests
#check IsingStability.Stopped.ClockGrid.Schedule.meet_meas
#check IsingStability.Stopped.ClockGrid.Schedule.meet_pi
#check IsingStability.Stopped.ClockGrid.Schedule.meet_gen
#check IsingStability.Stopped.ClockGrid.Schedule.test_meas
#check IsingStability.Stopped.ClockGrid.Schedule.test_small
#check IsingStability.Stopped.ClockGrid.Schedule.code_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.code_inj
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.hit_le
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.discrepancy
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.family_discrepancy
#check IsingStability.Stopped.ClockGrid.Schedule.graph_support
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.finite_counts
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.actual_product
#check IsingStability.Stopped.Susc.Free.continuous_pair
#check IsingStability.Stopped.Susc.Free.continuous_finite
#check IsingStability.Stopped.Susc.Free.continuous_flux
#check IsingStability.Stopped.Susc.Free.flux_zero
#check IsingStability.Stopped.Susc.Free.flux_order
#check IsingStability.Stopped.Susc.Free.critical_of_cut
#check IsingStability.Stopped.ClockGrid.Schedule.avoids_mark_null
#check IsingStability.Stopped.ClockGrid.Schedule.off_thresholds_ae
#check IsingStability.Stopped.ClockGrid.Schedule.OffThresholds.test
#check IsingStability.Stopped.ClockGrid.Schedule.sectionOn_exists
#check IsingStability.Stopped.ClockGrid.Schedule.SectionOn.read
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.code_finite
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.code_law
#check IsingStability.Stopped.ClockGrid.Schedule.select_ae
#check IsingStability.Stopped.ClockGrid.Schedule.reassemble_meas
#check IsingStability.Stopped.ClockGrid.Schedule.stream_reassemble
#check IsingStability.Stopped.ClockGrid.Schedule.stream_event
#check IsingStability.Stopped.ClockGrid.Schedule.decoder_event
#check IsingStability.Stopped.ClockGrid.Schedule.ordered_event
#check IsingStability.Stopped.ClockGrid.Schedule.prefixes_event
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.law
#check IsingStability.Stopped.ClockGrid.Schedule.heatHistory_event
#check IsingStability.Stopped.ClockGrid.Schedule.spins_joint
#check IsingStability.Stopped.ClockGrid.Schedule.spins_measurable
#check IsingStability.Stopped.ClockGrid.Schedule.prefixes_good
#check IsingStability.Stopped.ClockGrid.Schedule.spins_eq
#check IsingStability.Stopped.ClockGrid.Schedule.ordered_exact
#check IsingStability.Stopped.ClockGrid.Schedule.ordered_bins
#check IsingStability.Stopped.ClockGrid.Schedule.reconstruct
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.solve_on_points
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.indistinguishable
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.joint_law
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.spin_law
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.gap_eq
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.lemma61
#check IsingStability.Stopped.ClockGrid.Schedule.PoissonInput.cor62

section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.ClockGrid.Schedule IsingStability.Stopped.UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal
variable {d R : ℕ} {J h β : ℝ} (S : Schedule d J h β)
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M N : Ω → Measure (Point d)} {P : Ω' → Measure (Point d)}
    {X Y : Ω → Spins d} {Z : Ω' → Spins d}
    (p : PoissonInput μ M) (q : PoissonInput ν P)
    (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t))
    (hy : ∀ᵐ t ∂μ, Harris J h β (N t) (Y t))
    (hz : ∀ᵐ t ∂ν, Harris J h β (P t) (Z t))
    {K : Type} [Fintype K] (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hj : Pairwise (Function.onFun Disjoint B))
    (hf : ∀ k, intensity d (B k) ≠ ⊤)

example : intensity d {p | p.1 = origin} = 0 := intensity_zero d

example (A : Set (Point d)) :
    Tendsto (fun n => intensity d (Schedule.trunc A n)) atTop (𝓝 (intensity d A)) :=
  trunc_limit _ _ (intensity_zero d)

example : PoissonInput (common d) S.points := S.borel_input hd hJ hb

example (c : K → ℕ) :
    common d {ω | ∀ k, S.points ω (B k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (B k)).toReal (c k)) :=
  (S.borel_input hd hJ hb).2 K B hm hj hf c

example :
    (common d).map (fun ω k => ⌊(S.points ω (B k)).toReal⌋₊) =
      Measure.pi (fun k => markPoisson (intensity d (B k)).toReal) :=
  (S.borel_law hd hJ hb B hm hj hf).2.2

example (k : K) : ∀ᵐ ω ∂μ, M ω (B k) = (↑⌊(M ω (B k)).toReal⌋₊ : ℝ≥0∞) :=
  p.integer (hm k) (hf k)

example : μ.map (fun ω k => M ω (B k)) = ν.map (fun ω k => P ω (B k)) :=
  p.tests q B hm hf

example : ∀ᵐ ω ∂μ, ∀ i, Schedule.code (M ω) i ≠ ⊤ := p.code_finite

example : μ.map (Schedule.code ∘ M) = ν.map (Schedule.code ∘ P) := p.code_law q

example : μ.map M = ν.map P := p.law hd q

example (F : List (Point d) → Prop) (he : listTest F) :
    MeasurableSet {p : (Span × Span) × Measure (Point d) |
      F (S.ordered hd hJ hb p.2 R p.1.1 p.1.2)} :=
  S.ordered_event hd hJ hb R F he

example (F : Record d J h β R → Prop) :
    MeasurableSet {p : Span × Measure (Point d) | F (S.prefixes hd hJ hb R p.2 p.1)} :=
  S.prefixes_event hd hJ hb R F

example (F : Shot d J h β R → Prop) :
    MeasurableSet {p : Span × Measure (Point d) | F (S.heatHistory hd hJ hb R p.2 p.1)} :=
  S.heatHistory_event hd hJ hb R F

example : Measurable (S.spins hd hJ hb) := S.spins_measurable hd hJ hb

example :
    ∀ᵐ t ∂μ, ∀ R a b, a ≤ b → ∀ l, ReadsPoints (M t) R a b l ↔ l = S.ordered hd hJ hb (M t) R a b :=
  (S.reconstruct hd hJ hb p).mono fun _ h => h.1

example : ∀ᵐ t ∂μ, FiniteCones (S.heatHistory hd hJ hb) (M t) :=
  (S.reconstruct hd hJ hb p).mono fun _ h => h.2.2.1

example : ∀ᵐ t ∂μ, ∀ W, Harris J h β (M t) W ↔ W = S.spins hd hJ hb (M t) :=
  (S.reconstruct hd hJ hb p).mono fun _ h => h.2.2.2.1

example (he : M =ᵐ[μ] N) : ∀ᵐ t ∂μ, ∀ x c z, X t x c z = Y t x c z :=
  p.indistinguishable hd hJ hb he hx hy

example : μ.map (fun t => (M t,X t)) = ν.map (fun t => (P t,Z t)) :=
  p.joint_law hd hJ hb q hx hz

example : AEMeasurable X μ := (p.spin_law hd hJ hb hx S).1

example (x : Span) : gapAt μ X x = uInfinity d J h β x.val :=
  (p.lemma61 hd hJ hb hx x 1 le_rfl 5 le_rfl).1

example (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation (fun t => gapAt μ X ⟨max t 0,le_max_right _ _⟩) ↔ StableForAllBudgets d J h β κ :=
  (p.cor62 hd hJ hb hx κ hk).1
end


section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.ClockGrid.Schedule IsingStability.Stopped.UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω : Type} {W : Prefixes Ω d J h β} {t : Ω}
    {S : Schedule d J h β} {ω : Space d}
    {X : Span → Bool → Spin (Fin d → ℤ)}

example (hc : GoodPrefixes W t) (R : ℕ) (x : Span) :
    shield W R t x (layer W R t x) :=
  hc.shielded R x

example (hc : GoodPrefixes W t) (R : ℕ) (x : Span) :
    (solve W R t x).1 = W R t x :=
  hc.word R x

example (hg : S.Good ω) :
    GoodPrefixes (fun R t x => (S.cube R t x).1) ω.1 :=
  hg.prefixes

example [MeasurableSpace Ω] (hw : ∀ U (F : Record d J h β U → Prop),
    MeasurableSet {p : Span × Ω | F (W U p.2 p.1)}) (n : ℕ) :
    MeasurableSet {p : Span × Ω | layer W R p.2 p.1 = n} :=
  layer_event W hw R n

example [MeasurableSpace Ω] (hw : ∀ U (F : Record d J h β U → Prop),
    MeasurableSet {p : Span × Ω | F (W U p.2 p.1)}) (G : Shot d J h β R → Prop) :
    MeasurableSet {p : Span × Ω | G (solve W R p.2 p.1)} :=
  solve_event W hw R G

example (a b : Record d J h β R) :
    Follows (finiteShot a) (finiteShot (clockConcat _ a b)) :=
  finiteShot_prefix a b

example (hc : GoodPrefixes W t) (x : Span) (hr : R + layer W R t x ≤ U)
    {z : Shot d J h β U} (hz : followsHeat z) (he : z.1 = W U t x) :
    solve W R t x = clipAtom _ (clockInclude d ((Nat.le_add_right _ _).trans hr)) z :=
  hc.large hr hz he

example (hc : GoodPrefixes W t) : CoherentPath (solve W) t :=
  hc.coherent

example (hc : GoodPrefixes W t) : FiniteCones (solve W) t :=
  hc.cones

example (hc : GoodPrefixes W t)
    {Ω' : Type} {Q : Paths Ω' d J h β} {u : Ω'} (hq : CoherentPath Q u)
    (he : ∀ R x, W R t x = (Q R u x).1) :
    ∀ R x, solve W R t x = Q R u x :=
  hc.unique hq he

example (hg : S.Good ω) :
    ∀ R x, solve (fun R t x => (S.cube R t x).1) R ω.1 x = S.cube R ω.1 x :=
  hg.solution

example (hg : S.Good ω) :
    Harris J h β (S.points ω) (S.latticeSpin ω.1) :=
  hg.harris

example (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    {a b : Span} (hab : a ≤ b) :
    clockContinue (clockBins d J h β) (torusProb J h β) (torusDepth (clockCentre d R)) (R+1)
      (fun c => X a c ∘ latticeSite) (S.rings R a b ω.1) (fun c => X b c ∘ latticeSite) :=
  hg.continuation hx R hab

example (hg : S.Good ω) (hx : Harris J h β (S.points ω) X) :
    CoherentPath (S.externalShots X) ω.1 :=
  hg.coherent hx

example (hg : S.Good ω) :
    Harris J h β (S.points ω) X ↔ X = S.latticeSpin ω.1 :=
  hg.harris_iff

example (hg : S.Good ω) : ∃! X, Harris J h β (S.points ω) X :=
  hg.harris_unique

example (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : Span) : X t false ≤ X t true :=
  hg.harris_order hx hJ hb t

example (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : Span) (z : Fin d → ℤ) :
    (if X t true z ≠ X t false z then (1:ℝ) else 0) =
      (spinSign (X t true z) - spinSign (X t false z)) / 2 :=
  hg.harris_indicator hx hJ hb t z

example (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (R : ℕ) (t : Span) :
    (∃ r, t.val < r ∧ ∀ y : Span, t.val ≤ y.val → y.val < r → ∀ c (i : ClockCube d R),
      X y c (latticeSite i) = X t c (latticeSite i)) ∧
    (0 < t.val → ∃ l : ℝ, 0 ≤ l ∧ l < t.val ∧ ∀ y y' : Span,
      l < y.val → y.val < t.val → l < y'.val → y'.val < t.val → ∀ c (i : ClockCube d R),
      X y c (latticeSite i) = X y' c (latticeSite i)) :=
  hg.harris_sides hx R t

end

section
open IsingStability.Stopped.Susc
variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

example (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    (gibbsProb J 0 β x + gibbsProb J 0 β (fullFlip i x)) * (1 - (tilt J β i x)^2) =
      4 * edge J β i x :=
  paired_variance hl J β i x

example (i : TorusSite d L) :
    ∑ x, gibbsProb J 0 β x * (1 - (tilt J β i x)^2) = ∑ x, 2 * edge J β i x :=
  site_variance hl J β i

example (w : TorusSite d L → ℝ) :
    energy J β (linearSpin w) =
      ∑ i, (w i)^2 * (1 - ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) :=
  linear_energy hl J β w

example (w : TorusSite d L → ℝ) :
    mswSpectralGap d L (β*J) * (∑ i, ∑ j, w i * w j * corr J β i j) +
      (∑ i, (w i)^2 * ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) ≤ ∑ i, (w i)^2 :=
  linear_bound hl J β w

example (A : Finset (TorusSite d L)) :
    mswSpectralGap d L (β*J) * second J β A +
      (∑ i ∈ A, ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) ≤ A.card :=
  corrected_block hl J β A
end

section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.ClockGrid.Schedule IsingStability.Stopped.UniformMark
open MeasureTheory Filter
variable {d : ℕ} {J h β : ℝ} (S : Schedule d J h β)
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

example (A : Set Mark) (hm : MeasurableSet A) (hz : unitLaw A = 0) :
    ∀ᵐ ω ∂common d, ∀ p : Point d, S.points ω {p} ≠ 0 → p.2.2 ∉ A :=
  S.avoids_mark_null hd hJ hb A hm hz

example :
    ∀ᵐ ω ∂common d, OffThresholds J h β (S.points ω) :=
  S.off_thresholds_ae hd hJ hb

example {M : Measure (Point d)} (ht : OffThresholds J h β M)
    (p : Point d) (hp : M {p} ≠ 0) (σ : Spin (Fin d → ℤ)) :
    p.2.2.val ≤ latticeProb J h β p.2.1 σ ↔ p.2.2.val < latticeProb J h β p.2.1 σ :=
  ht.test p hp σ
end


section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockPast
open IsingStability.Stopped.UniformMark IsingStability.Stopped.ClockGrid.Schedule
open MeasureTheory Filter Topology
open scoped ENNReal symmDiff
variable {d R : ℕ} {J h β : ℝ} {T a b : Span} {K I : Type} [Fintype K] [Fintype I]
    (S : Schedule d J h β) (hd : 0 < d)
    {A C : Set (Point d)} (ha : MeasurableSet A) (hc : MeasurableSet C)
    (B : K → Set (Point d)) (hm : ∀ k, MeasurableSet (B k))
    (hj : Pairwise (Function.onFun Disjoint B)) (c : K → ℕ)

example : intensity d (cellBox d R T) ≠ ⊤ := cellBox_finite _ _ _

example : MeasurableSet (cellBox d R T) := cellBox_measurable _ _ _

example : (Measure.comap (Subtype.val : Span → ℝ) volume) (Set.Ioc a b) =
    ENNReal.ofReal (b.val-a.val) := span_volume _ _

example (hab : a ≤ b) (E : ClockCube d R → Set Mark) (he : ∀ x, MeasurableSet (E x)) :
    intensity d (cylinder a b E) = ENNReal.ofReal ((b.val-a.val) * markArea E) :=
  cylinder_intensity hab E he

example : Temporal A := temporal_borel ha

example : Temporal (A ∪ Cᶜ) := temporal_union (temporal_borel ha) (temporal_compl (temporal_borel hc))

example : Pairwise (Function.onFun Disjoint (isolate B)) := isolate_disjoint B

example : isolate B = B := isolate_eq hj

example (k : K) : MeasurableSet (isolate B k) := isolate_measurable hm k

example (s : Finset Span) : ∃ (N : ℕ) (u : ℕ → Span), Monotone u ∧ u 0 = origin ∧
    u N = T ∧ ∀ t ∈ s, ∃ i, u i = t := covering_grid s T

example : MeasurableSet {ω | ∀ k, S.points ω (B k) = c k} := S.counts_meas hd B hm c

example (l u : I → Span) (hlu : ∀ i, l i ≤ u i) (hs : Separated l u Finset.univ)
    (r : I → ℕ) (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (he : ∀ i k x, MeasurableSet (E i k x)) (k : K) :
    (intensity d (strips l u E k)).toReal = ∑ i, ((u i).val-(l i).val) * markArea (E i k) :=
  strips_intensity hlu hs E he k

example : common d {ω | ∀ k, S.points ω (cellBox d R T ∩ isolate B k) = c k} =
    ∏ k, ENNReal.ofReal (poissonWeight (intensity d (cellBox d R T ∩ isolate B k)).toReal (c k)) :=
  S.box_isolate_atoms hd R T B hm c

example (hb : ∀ k, B k ⊆ cellBox d R T) : common d {ω | ∀ k, S.points ω (B k) = c k} =
    ∏ k, ENNReal.ofReal (poissonWeight (intensity d (B k)).toReal (c k)) :=
  S.box_atoms hd R T B hm hj hb c

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Measure (Point d)} (p : PoissonInput μ M)

example (hf : intensity d A ≠ ⊤) (j : ℕ) :
    (∫⁻ ω, (Nat.choose ⌊(M ω A).toReal⌋₊ j : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal ((intensity d A).toReal ^ j / (j.factorial : ℝ)) :=
  p.factorial_moment ha hf j

example : (∫⁻ ω, M ω A ∂μ) = intensity d A := p.mean ha

example : μ.bind M = intensity d := p.mean_measure

example (f : Point d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ x, f x ∂M ω ∂μ) = ∫⁻ x, f x ∂intensity d := p.campbell hf

example : μ {ω | M ω A ≠ M ω C} ≤ intensity d (A ∆ C) := p.discrepancy ha hc

example (D : K → Set (Point d)) (hd' : ∀ k, MeasurableSet (D k)) :
    μ {ω | ∃ k, M ω (B k) ≠ M ω (D k)} ≤ intensity d (⋃ k, B k ∆ D k) :=
  p.family_discrepancy hm hd'

example (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    μ.map (fun ω k => M ω (B k)) =
      Measure.pi (fun k => PoissonInput.countLaw (intensity d (B k)).toReal) :=
  p.finite_counts B hm hj hf

example {W : Type} (F : W → Set (Point d)) (hm' : ∀ w, MeasurableSet (F w))
    (hj' : Pairwise (Function.onFun Disjoint F)) (hf : ∀ w, intensity d (F w) ≠ ⊤) :
    μ.map (fun ω w => M ω (F w)) =
      Measure.infinitePi (fun w => PoissonInput.countLaw (intensity d (F w)).toReal) :=
  p.actual_product F hm' hj' hf
end


section
open IsingStability.Stopped.Susc IsingStability.Stopped.Susc.Free
variable {d r L : ℕ} {J h β κ βc : ℝ} (hl : 3 ≤ L) (hr : 2*r+1 ≤ L)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (hc : 0 ≤ βc) (hk : 0 ≤ κ) (hd : 0 < d)
    (x y : PhaseSite d) (A B : Finset (PhaseSite d))
example {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {E : Finset (V × V)} {F : Finset (W × W)} {e : V → W}
    (he : Function.Injective e) (hs : ∀ i j, (i,j) ∈ E → (e i,e j) ∈ F) (i j : V) :
    pair (β*J) E i j ≤ pair (β*J) F (e i) (e j) :=
  pair_subgraph (mul_nonneg hb hJ) he hs i j
example (i j : TorusSite d L) :
    pair (β*J) (periodic d L) i j = corr J β i j := periodic_pair J β i j
example (hs : A ⊆ B) :
    finiteCorr (β*J) A x y ≤ finiteCorr (β*J) B x y :=
  finiteCorr_mono (mul_nonneg hb hJ) x y hs
example : Set.InjOn (place (d := d) r hl) ↑(cube d r) := place_inj d hl hr
example : finiteCorr (β*J) (cube d r) x y ≤ corr J β (place r hl x) (place r hl y) :=
  cube_periodic (mul_nonneg hb hJ) hl hr x y
example : limitCorr (β*J) x y = G (β*J) (y-x) := limit_translate (mul_nonneg hb hJ) x y
example : Tendsto (fun n => finiteCorr (β*J) (cube d n) x y) atTop (𝓝 (G (β*J) (y-x))) :=
  cube_tendsto (mul_nonneg hb hJ) x y
example : Tendsto (fun C : Finset (PhaseSite d) => finiteCorr (β*J) C x y)
    atTop (𝓝 (G (β*J) (y-x))) := free_tendsto (mul_nonneg hb hJ) x y
example : Dominates d J β (G (β*J)) := dominates (mul_nonneg hb hJ) d
example (hβ : βc ≤ β) : G (βc*J) x ≤ G (β*J) x :=
  limit_coupling (mul_nonneg hc hJ) (mul_le_mul_of_nonneg_right hβ hJ) x
example (hu : ¬Summable (G (d := d) (β*J))) : StaticInput d J β :=
  nonsummable_static (mul_nonneg hb hJ) hu
example {m : ℝ} (hm : 0 < m) (ho : ∀ z : PhaseSite d, m^2 ≤ G (β*J) z) :
    StaticInput d J β := order_static hd (mul_nonneg hb hJ) hm ho
example (hβ : βc ≤ β) (hu : Critical d J βc) : StaticInput d J β :=
  critical_static hJ hc hβ hu
example (hβ : βc ≤ β) (hu : Critical d J βc) : ArbitrarilySmallGap d (β*J) :=
  critical_gap hJ hc hβ hu
example (hu : 2 ≤ d → h = 0 → βc ≤ β → Critical d J βc)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc :=
  critical_region hd J h β βc κ hJ hb hk hc hu hp
example (hp : HasPolyTime d (gibbsHalfTime d J 0 β κ)) :
    Summable (G (d := d) (β*J)) := polylog_summable hd hJ hb hk hp
end

section
open MeasureTheory IsingStability.Stopped.ClockGrid IsingStability.Stopped.UniformMark
open IsingStability.Stopped.ClockGrid.Schedule
open scoped ENNReal
variable {d : ℕ} {J h β : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}
    {A : Set (Point d)} (ha : MeasurableSet A) (hi : intensity d A = ⊤)
example : Tendsto (fun n => (intensity d (trunc A n)).toReal) atTop atTop := trunc_grows hi
example (k : ℕ) :
    Tendsto (fun n => ENNReal.ofReal (poissonWeight (intensity d (trunc A n)).toReal k))
      atTop (𝓝 0) := trunc_mass_zero hi k
example (hP : PoissonInput μ M) : ∀ᵐ ω ∂μ, M ω A = ⊤ := hP.infinite_mass ha hi
example (S : Schedule d J h β) (hP : PoissonInput (common d) S.points) :
    ∀ᵐ ω ∂common d, S.points ω A = ⊤ := points_infinite S hP ha hi
end

section
open IsingStability.Stopped.Susc.Free
variable {d : ℕ} {K J β βc : ℝ} (hJ : 0 ≤ J)
example (r : ℕ) : Continuous (flux d r) := continuous_flux d r
example (hK : 0 ≤ K) (hs : Summable (G (d := d) K)) :
    Tendsto (fun r => flux d r K) atTop (𝓝 0) := flux_zero hK hs
example (hb : 0 ≤ β) (hc : Cut d J β) (hm : 0 < slabMStar d J β) (r : ℕ) :
    1 ≤ flux d r (β*J) := flux_order hJ hb hc hm r
example (hc : 0 ≤ βc) (hm : ∃ᶠ b in 𝓝[>] βc, 0 < slabMStar d J b)
    (hf : ∀ b > βc, Cut d J b) : Critical d J βc :=
  critical_of_cut hJ hc hm hf
end

