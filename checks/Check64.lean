import FullTorus
import ClockProjective
import WindowCounterProjection

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.mswFlip
#print IsingStability.Stopped.mswNegForward
#print IsingStability.Stopped.reversibleMatrix
#print IsingStability.Stopped.mswSpectralGap
#print IsingStability.Stopped.MSWInput
#print IsingStability.Stopped.slowScale
#print IsingStability.Stopped.IsingRegion
#print IsingStability.Stopped.FullTorusCharacterization
#print IsingStability.Stopped.MOResetConditions
#print IsingStability.Stopped.CDRInput
#print IsingStability.Stopped.CubeWeakMixing
#print IsingStability.Stopped.MOWeakMixing
#print IsingStability.Stopped.MOWeakFor
#print IsingStability.Stopped.MOWeakInput
#print IsingStability.Stopped.MOSubcriticalFor
#print IsingStability.Stopped.MOSubcriticalInput
#print IsingStability.Stopped.MeanBridge
#print IsingStability.Stopped.MeanRelaxation
#print IsingStability.Stopped.UniformSpinEstimate
#print IsingStability.Stopped.ProcessMarginals
#print IsingStability.Stopped.SignedClockInput
#print IsingStability.Stopped.ClockAtom
#print IsingStability.Stopped.projectJoint
#print IsingStability.Stopped.CubeWitness
#print IsingStability.Stopped.CompatibleCubes
#print IsingStability.Stopped.CompatibleClockInput
#check IsingStability.Stopped.eigen_evolve
#check IsingStability.Stopped.heat_eigen_evolve
#check IsingStability.Stopped.heat_eigen_diagonal
#check IsingStability.Stopped.heat_eigen_mean_zero
#check IsingStability.Stopped.msw_rate
#check IsingStability.Stopped.msw_conjugate
#check IsingStability.Stopped.heat_eigen_normalize
#check IsingStability.Stopped.heat_eigen_witness
#check IsingStability.Stopped.gibbs_distance_ge_eigen
#check IsingStability.Stopped.reversible_symmetric
#check IsingStability.Stopped.reversible_trace_pos
#check IsingStability.Stopped.eigen_time_scalar
#check IsingStability.Stopped.gibbs_time_ge_eigen
#check IsingStability.Stopped.classical_time_ge_eigen
#check IsingStability.Stopped.eigen_quarter_half
#check IsingStability.Stopped.positive_trace_eigen
#check IsingStability.Stopped.reversible_forward
#check IsingStability.Stopped.msw_positive_eigen
#check IsingStability.Stopped.clock_spin_limit
#check IsingStability.Stopped.clock_spin_error
#check IsingStability.Stopped.spin_mean_compare
#check IsingStability.Stopped.msw_gap_least
#check IsingStability.Stopped.msw_eigen_to_heat
#check IsingStability.Stopped.msw_gap_eigen
#check IsingStability.Stopped.sideMean_eq
#check IsingStability.Stopped.pair_mean_bound
#check IsingStability.Stopped.sideMean_cauchy
#check IsingStability.Stopped.sideMean_tendsto
#check IsingStability.Stopped.phaseMean_gap
#check IsingStability.Stopped.phaseMove_add
#check IsingStability.Stopped.phaseMove_ne
#check IsingStability.Stopped.phaseMove_range
#check IsingStability.Stopped.phaseReset_sum
#check IsingStability.Stopped.phaseReset_flip
#check IsingStability.Stopped.phaseReset_local
#check IsingStability.Stopped.phaseReset_translate
#check IsingStability.Stopped.phaseField_bound
#check IsingStability.Stopped.phaseReset_bound
#check IsingStability.Stopped.phaseReset_attractive
#check IsingStability.Stopped.phase_reset_conditions
#check IsingStability.Stopped.signedCoord_include
#check IsingStability.Stopped.clockInclude_centre
#check IsingStability.Stopped.clockInclude_depth
#check IsingStability.Stopped.clockInclude_trans
#check IsingStability.Stopped.clockInclude_prob
#check IsingStability.Stopped.clockThresholds_sub
#check IsingStability.Stopped.clockThresholds_eq
#check IsingStability.Stopped.phaseCube_mem
#check IsingStability.Stopped.phaseEmbed_injective
#check IsingStability.Stopped.phaseEmbed_center
#check IsingStability.Stopped.phaseEmbed_range
#check IsingStability.Stopped.phaseEmbed_move
#check IsingStability.Stopped.phaseRead_embed
#check IsingStability.Stopped.phaseField_cube
#check IsingStability.Stopped.phaseReset_cube
#check IsingStability.Stopped.clockRead_identity
#check IsingStability.Stopped.clockRead_update
#check IsingStability.Stopped.clockRead_history
#check IsingStability.Stopped.clockRead_bounds
#check IsingStability.Stopped.clockRead_nested
#check IsingStability.Stopped.phaseSwap_sign
#check IsingStability.Stopped.graphEnergy_scale
#check IsingStability.Stopped.graphEnergy_swap
#check IsingStability.Stopped.frozenGibbs_scale
#check IsingStability.Stopped.frozenEnergy_swap
#check IsingStability.Stopped.frozenPartition_swap
#check IsingStability.Stopped.frozenGibbs_swap
#check IsingStability.Stopped.frozenProb_scale
#check IsingStability.Stopped.clockInclude_active
#check IsingStability.Stopped.finiteGraphic_nested
#check IsingStability.Stopped.finiteGraphic_interval_anti
#check IsingStability.Stopped.cubeMean_swap
#check IsingStability.Stopped.cubeSpread_swap
#check IsingStability.Stopped.cubeSpread_scale
#check IsingStability.Stopped.cubeSpread_abs_scale
#check IsingStability.Stopped.clockAppend_eq
#check IsingStability.Stopped.clockDelete_snoc
#check IsingStability.Stopped.clockEncode_append
#check IsingStability.Stopped.clockClip_append
#check IsingStability.Stopped.clockDelete_states
#check IsingStability.Stopped.clockClip_history
#check IsingStability.Stopped.odd_side_prefix
#check IsingStability.Stopped.cdr_weak_mixing
#check IsingStability.Stopped.cube_weak_mixing_radius
#check IsingStability.Stopped.cellProduct_snoc
#check IsingStability.Stopped.clockSite_sum
#check IsingStability.Stopped.clockSlice_succ
#check IsingStability.Stopped.clockSlice_clip
#check IsingStability.Stopped.rawHistory_reset
#check IsingStability.Stopped.resetLaw_test
#check IsingStability.Stopped.resetLaw_atom
#check IsingStability.Stopped.WindowWitness.reset
#check IsingStability.Stopped.recordAtom_empty
#check IsingStability.Stopped.recordAtom_append
#check IsingStability.Stopped.clockSlice_empty
#check IsingStability.Stopped.clockSlice_append
#check IsingStability.Stopped.clockSlice_atom
#check IsingStability.Stopped.plusMass_reset
#check IsingStability.Stopped.WindowWitness.plusMass_empty
#check IsingStability.Stopped.WindowWitness.plusMass_lb
#check IsingStability.Stopped.reset_incompatible
#check IsingStability.Stopped.clockClip_mass
#check IsingStability.Stopped.clockCube_outer
#check IsingStability.Stopped.cubeClock_exists
#check IsingStability.Stopped.clock_obstruct_all_larger
#check IsingStability.Stopped.adjacent_terminal_obstruction
#check IsingStability.Stopped.pushMass_test
#check IsingStability.Stopped.pushMass_pos
#check IsingStability.Stopped.sum_finite_fibers
#check IsingStability.Stopped.projectJoint_nonneg
#check IsingStability.Stopped.clockAtom_hasSum
#check IsingStability.Stopped.clockJointMass_summable
#check IsingStability.Stopped.projectJoint_test
#check IsingStability.Stopped.msw_distance
#check IsingStability.Stopped.msw_time
#check IsingStability.Stopped.gap_to_slow
#check IsingStability.Stopped.slow_of_spectral_bound
#check IsingStability.Stopped.odd_torus_slow_mixing
#check IsingStability.Stopped.signed_atom_error
#check IsingStability.Stopped.signed_word_error
#check IsingStability.Stopped.slow_ratio
#check IsingStability.Stopped.no_poly_of_frequent_slow
#check IsingStability.Stopped.odd_slow_frequent
#check IsingStability.Stopped.msw_no_poly
#check IsingStability.Stopped.cubePatch_inside
#check IsingStability.Stopped.cubePatch_outside
#check IsingStability.Stopped.cubePatch_embed
#check IsingStability.Stopped.cubeProb_frozen
#check IsingStability.Stopped.cube_invariant_iff
#check IsingStability.Stopped.mo_weak_iff_gibbs
#check IsingStability.Stopped.relaxation_of_mean_difference
#check IsingStability.Stopped.mean_bridge_iff
#check IsingStability.Stopped.mean_relaxation_of_bridge
#check IsingStability.Stopped.phase_mean_relaxation
#check IsingStability.Stopped.marked_mean_relaxation
#check IsingStability.Stopped.recordAtom_nonneg
#check IsingStability.Stopped.recordAtom_sum
#check IsingStability.Stopped.projectJoint_marginals
#check IsingStability.Stopped.projectJoint_moment
#check IsingStability.Stopped.restrict_origin_estimate
#check IsingStability.Stopped.mo_weak_of_bridge
#check IsingStability.Stopped.mo_subcritical_of_bridge
#check IsingStability.Stopped.nonzero_field_relaxation
#check IsingStability.Stopped.subcritical_zero_relaxation
#check IsingStability.Stopped.clockJoint_cell
#check IsingStability.Stopped.projectJoint_support
#check IsingStability.Stopped.projectJoint_witness
#check IsingStability.Stopped.classical_exponential_relaxation
#check IsingStability.Stopped.stability_of_ising_region
#check IsingStability.Stopped.clockBins_eq
#check IsingStability.Stopped.clockBins_mem
#check IsingStability.Stopped.clockBins_bounds
#check IsingStability.Stopped.cubeWitness_iff
#check IsingStability.Stopped.cubeWitness_exists
#check IsingStability.Stopped.CubeWitness.summable
#check IsingStability.Stopped.CubeWitness.project
#check IsingStability.Stopped.rapid_requires_region
#check IsingStability.Stopped.stability_requires_region
#check IsingStability.Stopped.fixed_range_requires_region
#check IsingStability.Stopped.slow_all_sides
#check IsingStability.Stopped.relaxation_requires_region
#check IsingStability.Stopped.slow_integer_times
#check IsingStability.Stopped.signed_window_compare
#check IsingStability.Stopped.signed_window_bound
#check IsingStability.Stopped.mean_bridge_of_signed_clock
#check IsingStability.Stopped.pushMass_indicator
#check IsingStability.Stopped.pushMass_trans
#check IsingStability.Stopped.pushMass_id
#check IsingStability.Stopped.clockRecord_induction
#check IsingStability.Stopped.clockClip_id
#check IsingStability.Stopped.clockClip_trans
#check IsingStability.Stopped.clipAtom_trans
#check IsingStability.Stopped.projectJoint_id
#check IsingStability.Stopped.projectJoint_trans
#check IsingStability.Stopped.process_relaxation
#check IsingStability.Stopped.nonzero_field_of_process
#check IsingStability.Stopped.subcritical_zero_of_process
#check IsingStability.Stopped.classical_relaxation_of_process
#check IsingStability.Stopped.full_torus_of_sufficiency
#check IsingStability.Stopped.full_torus_characterization
#check IsingStability.Stopped.full_torus_of_process
#check IsingStability.Stopped.full_torus_marked
#check IsingStability.Stopped.sparse_criteria_region
#check IsingStability.Stopped.clockInclude_refl
#check IsingStability.Stopped.CubeWitness.trans
#check IsingStability.Stopped.CubeWitness.tower
#check IsingStability.Stopped.clockTower_finite
#check IsingStability.Stopped.cube_laws_subsequence
#check IsingStability.Stopped.compatible_to_site
#check IsingStability.Stopped.limit_discrete_le
#check IsingStability.Stopped.limit_discrete_test
#check IsingStability.Stopped.projectJoint_plusCompatible
#check IsingStability.Stopped.clockJointMass_one
#check IsingStability.Stopped.windowWitness_of_tendsto
#check IsingStability.Stopped.cubeWitness_of_tendsto
#check IsingStability.Stopped.cubeWitness_bound
#check IsingStability.Stopped.cubeWitness_no_lift
#check IsingStability.Stopped.cubeWitness_not_surjective
#check IsingStability.Stopped.adjacent_not_surjective
#check IsingStability.Stopped.clockSum_lower
#check IsingStability.Stopped.clockSum_tendsto
#check IsingStability.Stopped.clockEnvelope_le
#check IsingStability.Stopped.clockEnvelope_summable
#check IsingStability.Stopped.projectJoint_tendsto
#check IsingStability.Stopped.compatible_of_eventual
#check IsingStability.Stopped.compatible_of_separate
#check IsingStability.Stopped.compatible_iff_site
#check IsingStability.Stopped.compatible_iff_marked
#check IsingStability.Stopped.compatible_iff_limit
#check IsingStability.Stopped.uInfinity_compatible

section
variable {d L : ℕ} (hd : 0 < d) (hl : 3 ≤ L) (J h β βc κ r t : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (f : Spin (TorusSite d L) → ℝ) (hr : 0 < r) (hf : f ≠ 0)
    (he : heatQ (torusProb J h β) f = (-r) • f)

include he in
example : evolveAt (heatQ (torusProb J h β)) t f = Real.exp (-r*t) • f :=
  heat_eigen_evolve J h β r f he t

include he in
example : EntryFlow.flow (observableDual (referenceGen d L J h β κ)) t (heatDiag f) =
    Real.exp (-r*t) • heatDiag f := heat_eigen_diagonal J h β r f he κ t

include hl he hr in
example : (∑ x, gibbsProb J h β x * f x) = 0 := heat_eigen_mean_zero J h β r f he hl hr

include hl he hr hf in
example : ∃ x : Spin (TorusSite d L), ∀ s : ℝ, 0 ≤ s →
    Real.exp (-r*s) ≤ 2 * classicalTV J h β s x ∧
    ∀ k : ℝ, 0 ≤ k → Real.exp (-r*s) ≤ gibbsDistance d L J h β k s :=
  heat_eigen_witness hl J h β r hr f hf he

include hl he hr hf hJ hβ hk in
example (δ : ℝ) (hδ : 0 < δ) :
    Real.log (1/δ) / r ≤ mixingTime (referenceGen d L J h β κ) (torusGibbs d L J h β) δ :=
  gibbs_time_ge_eigen hl J h β hJ.le hβ r hr f hf he κ hk δ hδ

include hl he hr hf hJ hβ in
example (δ : ℝ) (hδ : 0 < δ) : Real.log (1/(2*δ)) / r ≤ classicalTime d L J h β δ :=
  classical_time_ge_eigen hl J h β hJ.le hβ r hr f hf he δ hδ

example (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    1/2 - 1/2 * spinSign (x i) * Real.tanh (β*J * ∑ j ∈ torusNbr i, spinSign (x j)) =
      isingRate β (torusLoss J 0 i x) := msw_rate J β i x

include hl in
example (x : Spin (TorusSite d L)) :
    mswNegForward d L (β*J) (fun y => gibbsProb J 0 β y * f y) x =
    -gibbsProb J 0 β x * heatQ (torusProb J 0 β) f x := msw_conjugate hl J β f x

include hl in
example : IsLeast {a : ℝ | 0 < a ∧ (mswNegForward d L (β*J)).HasEigenvalue a}
    (mswSpectralGap d L (β*J)) := msw_gap_least d hl J β

include hl in
example : 0 < mswSpectralGap d L (β*J) := (msw_gap_eigen d hl J β).1

include hl hk ht in
example : Real.exp (-(mswSpectralGap d L (β*J))*t) ≤ gibbsDistance d L J 0 β κ t :=
  msw_distance d hl J β κ t hk ht

include hl hJ hβ hk in
example {C : ℝ} (hC : 0 < C) (hg : mswSpectralGap d L (β*J) ≤ C * (Real.log L / L)^2) :
    Real.log 2 / C * (L:ℝ)^2 / (Real.log L)^2 ≤ gibbsHalfTime d J 0 β κ L :=
  let hs := slow_of_spectral_bound d hl J β κ hJ.le hβ hk hC hg
  hs.1.trans hs.2

example (hs : MSWInput d (βc*J)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ a b k : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k → βc*J ≤ b*a →
      ∀ l : ℕ, N ≤ l → Odd l →
        c * (l:ℝ)^2 / (Real.log l)^2 ≤ classicalQuarterTime d a 0 b l ∧
        classicalQuarterTime d a 0 b l ≤ gibbsHalfTime d a 0 b k l :=
  odd_torus_slow_mixing hs

include hJ hk in
example (hb : 0 ≤ βc) (hs : MSWInput d (βc*J)) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 βc κ) :=
  (msw_no_poly hs J βc κ hJ.le hb hk le_rfl).1

include hd hJ hβ hk in
example (hs : 2 ≤ d → MSWInput d (βc*J)) (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    d = 1 ∨ β < βc ∨ h ≠ 0 := rapid_requires_region hd J h β βc κ hJ.le hβ hk hs hp

include hd hJ hβ hk in
example (hs : 2 ≤ d → MSWInput d (βc*J)) (hp : FixedRangeMixing d J h β κ) :
    IsingRegion d h β βc := fixed_range_requires_region hd J h β βc κ hJ.le hβ hk hs hp

include hd hJ hβ in
example (hs : 2 ≤ d → MSWInput d (βc*J)) (hp : GapRelaxation (uInfinity d J h β)) :
    IsingRegion d h β βc := relaxation_requires_region hd J h β βc hJ.le hβ hs hp

include hd hJ hβ ht in
example : phaseMean d J h β true t - phaseMean d J h β false t = 2*uInfinity d J h β t :=
  phaseMean_gap hd J h β hJ.le hβ t ht

include hJ hβ in
example : MOResetConditions d J h β := phase_reset_conditions J h β d hJ.le hβ

include hJ in
example (hh : h ≠ 0) (hb : 0 < β) (hc : CDRInput d) : MOWeakMixing d J h β :=
  (mo_weak_iff_gibbs d J h β).mpr (cdr_weak_mixing J h β hJ hh hb hc)

include hd hJ in
example (hh : h ≠ 0) (hb : 0 < β) (hc : CDRInput d) (hm : MOWeakInput d) :
    GapRelaxation (uInfinity d J h β) := nonzero_field_relaxation hd J h β hJ hh hb hc hm

include hJ in
example (hd₂ : 2 ≤ d) (hb : 0 < β) (he' : β < βc) (hz : MOSubcriticalInput d J βc) :
    GapRelaxation (uInfinity d J 0 β) := subcritical_zero_relaxation hd₂ J β βc hJ hb he' hz

include hd in
example (m : Bool → ℝ → ℝ) (hm : SignedClockInput d J h β m) :
    MeanBridge d J h β m := mean_bridge_of_signed_clock hd J h β m hm

include hd hJ hβ hk in
example (hs : 2 ≤ d → MSWInput d (βc*J)) (hc : CDRInput d) (hm : MOWeakInput d)
    (hz : MOSubcriticalInput d J βc) :
    IsingRegion d h β βc ↔ FixedRangeMixing d J h β κ :=
  let a := full_torus_characterization hd J h β βc κ hJ hβ hk hs hc hm hz
  a.1.trans (a.2.1.trans a.2.2.1)

include hd hJ hβ hk in
example (hs : 2 ≤ d → MSWInput d (βc*J)) (hc : CDRInput d) (hm : MOWeakInput d)
    (hz : MOSubcriticalInput d J βc) (g : ℝ → ℝ) (hg : MarkedClockInput d J h β g) :
    FullTorusCharacterization d J h β βc κ g :=
  full_torus_marked hd J h β βc κ hJ hβ hk g hg
    (full_torus_characterization hd J h β βc κ hJ hβ hk hs hc hm hz)

include ht in
example : Antitone (fun R => Set.Icc (finiteGraphic d J h β false t R)
    (finiteGraphic d J h β true t R)) := finiteGraphic_interval_anti d J h β t ht

example (R S : ℕ) (hRS : R ≤ S) (y : ℝ) (Q : ClockJoint (ClockCube d S) (clockBins d J h β))
    (hq : CubeWitness d S J h β t y Q) :
    CubeWitness d R J h β t y (projectJoint _ (clockInclude d hRS) Q) := hq.project hRS

include hd hJ hβ ht in
example : ∃ q : CubeLaws d J h β,
    (∀ R, CubeWitness d R J h β t (uInfinity d J h β t) (q R)) ∧
    ∀ R S : ℕ, ∀ hRS : R ≤ S, projectJoint _ (clockInclude d hRS) (q S) = q R :=
  uInfinity_compatible hd J h β hJ.le hβ t ht

include hd hJ hβ ht in
example (R : ℕ) (hR : 1 ≤ R) :
    ∃ q, CubeWitness d R J h β t (uInfinity d J h β t) q ∧
      ∀ S, ∀ hRS : R < S, ∀ Q, CubeWitness d S J h β t (uInfinity d J h β t) Q →
        projectJoint _ (clockInclude d hRS.le) Q ≠ q :=
  cubeWitness_no_lift hd (cubeWitness_exists hd hR J h β hJ.le hβ t ht)

include hd hJ hβ in
example (g : ℝ → ℝ) : CompatibleClockInput d J h β g ↔
    ∀ s, 0 ≤ s → g s = uInfinity d J h β s := compatible_iff_limit hd J h β hJ.le hβ g

end
