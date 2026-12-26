import TransverseLocal
import PureTransverse
import FixedClockUniqueness
import TransverseStability

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Weighted.Bath
#print IsingStability.Stopped.Weighted.weight
#print IsingStability.Stopped.Weighted.Damped
#print IsingStability.Stopped.Weighted.dephasingRate
#print IsingStability.Stopped.Weighted.siteOp
#print IsingStability.Stopped.Weighted.branch
#print IsingStability.Stopped.Weighted.residue
#print IsingStability.Stopped.Weighted.torusSiteGen
#print IsingStability.Stopped.Weighted.siteRest
#print IsingStability.Stopped.Weighted.familyGen
#print IsingStability.Stopped.Weighted.referenceGen
#print IsingStability.Stopped.Weighted.SizeEstimate
#print IsingStability.Stopped.Weighted.CriterionConclusion
#print IsingStability.Stopped.Weighted.UniformStability
#print IsingStability.Stopped.Weighted.StableForAllBudgets
#print IsingStability.Stopped.Weighted.FixedRangeMixing
#print IsingStability.Stopped.Weighted.gibbsHalfTime
#print IsingStability.Stopped.Weighted.BathConclusions
#print IsingStability.Stopped.Weighted.FullTorusCharacterization
#print IsingStability.Stopped.Weighted.Nonresonant
#print IsingStability.Stopped.singleBathGen
#print IsingStability.Stopped.singleYBathGen
#print IsingStability.Stopped.globalParity
#print IsingStability.Stopped.globalYParity
#print IsingStability.Stopped.clockTV
#print IsingStability.Stopped.clockDiameter
#print IsingStability.Stopped.CompatibleCubes
#print IsingStability.Stopped.UnboundedClockLifts
#check IsingStability.Stopped.Weighted.weight_nonneg
#check IsingStability.Stopped.Weighted.weight_le_one
#check IsingStability.Stopped.Weighted.siteOp_apply
#check IsingStability.Stopped.Weighted.siteOp_trace
#check IsingStability.Stopped.Weighted.heisenbergSite_apply
#check IsingStability.Stopped.Weighted.siteGain_trace_dual
#check IsingStability.Stopped.Weighted.siteOp_trace_dual
#check IsingStability.Stopped.Weighted.observableDual_site
#check IsingStability.Stopped.Weighted.branch_gkls
#check IsingStability.Stopped.Weighted.balanced_branch
#check IsingStability.Stopped.Weighted.branch_X_apply
#check IsingStability.Stopped.Weighted.siteOp_jumps
#check IsingStability.Stopped.Weighted.siteOp_gkls
#check IsingStability.Stopped.Weighted.residue_branch
#check IsingStability.Stopped.Weighted.residue_gkls
#check IsingStability.Stopped.Weighted.siteOp_split
#check IsingStability.Stopped.Weighted.siteOp_z
#check IsingStability.Stopped.Weighted.inside_blocks
#check IsingStability.Stopped.Weighted.inside_flip
#check IsingStability.Stopped.Weighted.interior_updates
#check IsingStability.Stopped.Weighted.coreTensor_site
#check IsingStability.Stopped.Weighted.physical_inner
#check IsingStability.Stopped.Weighted.interior_updates_graph
#check IsingStability.Stopped.Weighted.physical_outer
#check IsingStability.Stopped.Weighted.fullCommon_eq
#check IsingStability.Stopped.Weighted.cut_decomp
#check IsingStability.Stopped.Weighted.common_z
#check IsingStability.Stopped.Weighted.common_invariant
#check IsingStability.Stopped.Weighted.common_gkls
#check IsingStability.Stopped.Weighted.common_trace
#check IsingStability.Stopped.Weighted.common_on_ball
#check IsingStability.Stopped.Weighted.cut_column
#check IsingStability.Stopped.Weighted.physical_split
#check IsingStability.Stopped.Weighted.cut_invariant
#check IsingStability.Stopped.Weighted.physical_marginals
#check IsingStability.Stopped.Weighted.physicalSite_gkls
#check IsingStability.Stopped.Weighted.cutGen_gkls
#check IsingStability.Stopped.Weighted.singleFlow_pos
#check IsingStability.Stopped.Weighted.singleFlow_trace
#check IsingStability.Stopped.Weighted.model_generator_identity
#check IsingStability.Stopped.Weighted.marginal_hasIntegral
#check IsingStability.Stopped.Weighted.single_flow_packed
#check IsingStability.Stopped.Weighted.matrixExit_eq
#check IsingStability.Stopped.Weighted.matrixExit_hasIntegral
#check IsingStability.Stopped.Weighted.survivorFlow_pos
#check IsingStability.Stopped.Weighted.propagatedExit_pos
#check IsingStability.Stopped.Weighted.propagatedExit_trace_pointwise
#check IsingStability.Stopped.Weighted.torus_speed_mass_bounds
#check IsingStability.Stopped.Weighted.traceOut_hasIntegral
#check IsingStability.Stopped.Weighted.phase_mix_norm
#check IsingStability.Stopped.Weighted.pauliGain_mix
#check IsingStability.Stopped.Weighted.pauliGain_norm
#check IsingStability.Stopped.Weighted.heisenbergSite_norm
#check IsingStability.Stopped.Weighted.siteOp_relabel
#check IsingStability.Stopped.Weighted.torusSiteGen_gkls
#check IsingStability.Stopped.Weighted.torusSiteGen_dual
#check IsingStability.Stopped.Weighted.relabel_torus_site
#check IsingStability.Stopped.Weighted.relabel_torus_sites
#check IsingStability.Stopped.Weighted.localSiteGen_gkls
#check IsingStability.Stopped.Weighted.torusSiteGen_eq_onSupport
#check IsingStability.Stopped.Weighted.torusSiteGen_local
#check IsingStability.Stopped.Weighted.torusSiteGen_entry
#check IsingStability.Stopped.Weighted.torusSite_Z_comm
#check IsingStability.Stopped.Weighted.torusSiteGen_disjoint
#check IsingStability.Stopped.Weighted.torusSiteGen_kills
#check IsingStability.Stopped.Weighted.torusSite_diagonal
#check IsingStability.Stopped.Weighted.torusSiteGen_split
#check IsingStability.Stopped.Weighted.torusSiteGen_defect
#check IsingStability.Stopped.Weighted.dephasingRate_pos
#check IsingStability.Stopped.Weighted.damped_iff
#check IsingStability.Stopped.Weighted.siteRest_gkls
#check IsingStability.Stopped.Weighted.site_split_zero
#check IsingStability.Stopped.Weighted.siteRest_Z_comm
#check IsingStability.Stopped.Weighted.siteDamping_nonneg
#check IsingStability.Stopped.Weighted.torusSiteGen_odd
#check IsingStability.Stopped.Weighted.torusSite_norm
#check IsingStability.Stopped.Weighted.torusSite_inducedNorm
#check IsingStability.Stopped.Weighted.torusSite_defectCost
#check IsingStability.Stopped.Weighted.davies_defect_sum
#check IsingStability.Stopped.Weighted.familyGen_gkls
#check IsingStability.Stopped.Weighted.familyGen_defect
#check IsingStability.Stopped.Weighted.reduced_pointwise
#check IsingStability.Stopped.Weighted.family_pointwise
#check IsingStability.Stopped.Weighted.reduced_propagation_bound
#check IsingStability.Stopped.Weighted.common_propagation_bound
#check IsingStability.Stopped.Weighted.familyGen_Z_comm
#check IsingStability.Stopped.Weighted.family_Z_comm
#check IsingStability.Stopped.Weighted.family_deltaZ_comm
#check IsingStability.Stopped.Weighted.dephasing_defect_eq
#check IsingStability.Stopped.Weighted.dephasing_site_load
#check IsingStability.Stopped.Weighted.dephasing_load
#check IsingStability.Stopped.Weighted.dephasing_increment
#check IsingStability.Stopped.Weighted.dephasing_site
#check IsingStability.Stopped.Weighted.dephasing_total_increment
#check IsingStability.Stopped.Weighted.dephasing_weighted
#check IsingStability.Stopped.Weighted.dephasing_family
#check IsingStability.Stopped.Weighted.dephasing_bounds
#check IsingStability.Stopped.Weighted.dephasing_explicit
#check IsingStability.Stopped.Weighted.dephasing_original_budget
#check IsingStability.Stopped.Weighted.departure_psd
#check IsingStability.Stopped.Weighted.fluxAt_nonneg
#check IsingStability.Stopped.Weighted.traceOut_osc_bound
#check IsingStability.Stopped.Weighted.traceOut_propagated
#check IsingStability.Stopped.Weighted.traceOut_global_bound
#check IsingStability.Stopped.Weighted.traceOut_min_bound
#check IsingStability.Stopped.Weighted.global_exit_cost
#check IsingStability.Stopped.Weighted.exit_cost_of_propagation
#check IsingStability.Stopped.Weighted.fluxAt_hasIntegral
#check IsingStability.Stopped.Weighted.integrated_telescope
#check IsingStability.Stopped.Weighted.live_osc_bound
#check IsingStability.Stopped.Weighted.flipResponse_initial
#check IsingStability.Stopped.Weighted.mass_le_coreWeight
#check IsingStability.Stopped.Weighted.center_trace_bounds
#check IsingStability.Stopped.Weighted.torus_center_trace_bounds
#check IsingStability.Stopped.Weighted.siteOp_blockPinch
#check IsingStability.Stopped.Weighted.physicalSite_pinch
#check IsingStability.Stopped.Weighted.cutGen_pinch
#check IsingStability.Stopped.Weighted.cutDual_pinch
#check IsingStability.Stopped.Weighted.cutDual_pinched
#check IsingStability.Stopped.Weighted.cut_common_max
#check IsingStability.Stopped.Weighted.center_oscillation_bounds
#check IsingStability.Stopped.Weighted.torus_center_oscillation
#check IsingStability.Stopped.Weighted.chart_pinched_le
#check IsingStability.Stopped.Weighted.chart_stop_transfer
#check IsingStability.Stopped.Weighted.torus_site_stop
#check IsingStability.Stopped.Weighted.torus_stopped_norm
#check IsingStability.Stopped.Weighted.torus_stopped_comparison
#check IsingStability.Stopped.Weighted.torus_cut_generator
#check IsingStability.Stopped.Weighted.torus_cut_evolution
#check IsingStability.Stopped.Weighted.cut_common_propagation
#check IsingStability.Stopped.Weighted.cut_reduced_propagation
#check IsingStability.Stopped.Weighted.physical_stopped_bounds
#check IsingStability.Stopped.Weighted.reduced_stopped_bounds
#check IsingStability.Stopped.Weighted.torusPinch_comm
#check IsingStability.Stopped.Weighted.torusCut_Z_decay
#check IsingStability.Stopped.Weighted.discard_ball_coherences
#check IsingStability.Stopped.Weighted.discard_ball_coherences_sum
#check IsingStability.Stopped.Weighted.discard_ball_coherences_box
#check IsingStability.Stopped.Weighted.switch_one_source
#check IsingStability.Stopped.Weighted.switch_source_load
#check IsingStability.Stopped.Weighted.switch_source_uniform
#check IsingStability.Stopped.Weighted.switchCost_torus
#check IsingStability.Stopped.Weighted.switching_by_load
#check IsingStability.Stopped.Weighted.switching_by_volume
#check IsingStability.Stopped.Weighted.switching_improved
#check IsingStability.Stopped.Weighted.one_step_box
#check IsingStability.Stopped.Weighted.one_step_half_of_budget
#check IsingStability.Stopped.Weighted.one_step_half_max
#check IsingStability.Stopped.Weighted.one_step_half
#check IsingStability.Stopped.Weighted.one_step_half_v2
#check IsingStability.Stopped.Weighted.torusLoss_collision_iff
#check IsingStability.Stopped.Weighted.torusLoss_same_spin
#check IsingStability.Stopped.Weighted.plusCount_with_spin
#check IsingStability.Stopped.Weighted.torusLoss_collision
#check IsingStability.Stopped.Weighted.torus_diagonal_generator
#check IsingStability.Stopped.Weighted.diagonal_maximum
#check IsingStability.Stopped.Weighted.diagonal_strict
#check IsingStability.Stopped.Weighted.zero_gen_gkls
#check IsingStability.Stopped.Weighted.zero_flow_diag
#check IsingStability.Stopped.Weighted.full_pinch_estimate
#check IsingStability.Stopped.Weighted.full_pinch_approx
#check IsingStability.Stopped.Weighted.gibbs_site
#check IsingStability.Stopped.Weighted.gibbs_stationary
#check IsingStability.Stopped.Weighted.fixed_perturb_source
#check IsingStability.Stopped.Weighted.fixed_perturb_norm
#check IsingStability.Stopped.Weighted.reference_pair
#check IsingStability.Stopped.Weighted.reference_quarter
#check IsingStability.Stopped.Weighted.gibbs_convergence
#check IsingStability.Stopped.Weighted.torusSiteGen_eq_balanced
#check IsingStability.Stopped.Weighted.referenceGen_eq_balanced
#check IsingStability.Stopped.Weighted.familyGen_eq_balanced
#check IsingStability.Stopped.Weighted.collision_witness
#check IsingStability.Stopped.Weighted.referenceGen_eq_balanced_iff
#check IsingStability.Stopped.phaseSwap_involutive
#check IsingStability.Stopped.phaseSwap_moves
#check IsingStability.Stopped.phaseSwap_local_flip
#check IsingStability.Stopped.globalParity_symmetry
#check IsingStability.Stopped.globalParity_commutes_X
#check IsingStability.Stopped.globalParity_commutes_diag
#check IsingStability.Stopped.torusLoss_reversal
#check IsingStability.Stopped.globalParity_commutes_jump
#check IsingStability.Stopped.globalParity_commutes_gibbs
#check IsingStability.Stopped.globalParity_gibbs_trace
#check IsingStability.Stopped.singleBath_gkls
#check IsingStability.Stopped.dissipator_right_symmetry
#check IsingStability.Stopped.singleBath_intertwine
#check IsingStability.Stopped.singleBath_conserved
#check IsingStability.Stopped.singleBath_flow
#check IsingStability.Stopped.singleBath_expectation
#check IsingStability.Stopped.projectedX_diagonal
#check IsingStability.Stopped.singleX_diagonal
#check IsingStability.Stopped.singleBath_gibbs
#check IsingStability.Stopped.ordered_X_entry
#check IsingStability.Stopped.globalParity_product
#check IsingStability.Stopped.globalParity_prod_univ
#check IsingStability.Stopped.sector_sandwich
#check IsingStability.Stopped.sector_plus_state
#check IsingStability.Stopped.sector_minus_state
#check IsingStability.Stopped.sector_plus_parity
#check IsingStability.Stopped.sector_minus_parity
#check IsingStability.Stopped.sector_orthogonal
#check IsingStability.Stopped.sector_distance
#check IsingStability.Stopped.singleBath_opposite
#check IsingStability.Stopped.singleBath_stationary_plus
#check IsingStability.Stopped.singleBath_stationary_minus
#check IsingStability.Stopped.singleBath_signs
#check IsingStability.Stopped.singleBath_distance
#check IsingStability.Stopped.singleBath_two_states
#check IsingStability.Stopped.singleBath_not_unique
#check IsingStability.Stopped.singleBath_not_mixing
#check IsingStability.Stopped.stationary_replacement_test
#check IsingStability.Stopped.stationary_diameter_le
#check IsingStability.Stopped.singleBath_distance_ge_one
#check IsingStability.Stopped.singleBath_no_half
#check IsingStability.Stopped.spinYPhase_not
#check IsingStability.Stopped.spinYPhase_conj
#check IsingStability.Stopped.spinYPhase_mul
#check IsingStability.Stopped.totalYPhase_flip
#check IsingStability.Stopped.globalYParity_symmetry
#check IsingStability.Stopped.globalYParity_commutes_Y
#check IsingStability.Stopped.globalYParity_commutes_diag
#check IsingStability.Stopped.globalYParity_commutes_jump
#check IsingStability.Stopped.globalYParity_commutes_gibbs
#check IsingStability.Stopped.globalYParity_gibbs_trace
#check IsingStability.Stopped.singleYBath_gkls
#check IsingStability.Stopped.singleYBath_intertwine
#check IsingStability.Stopped.singleYBath_conserved
#check IsingStability.Stopped.singleYBath_flow
#check IsingStability.Stopped.singleYBath_expectation
#check IsingStability.Stopped.projectedY_eq_X_diagonal
#check IsingStability.Stopped.singleYBath_diagonal
#check IsingStability.Stopped.singleYBath_gibbs
#check IsingStability.Stopped.ordered_Y_entry
#check IsingStability.Stopped.globalYParity_product
#check IsingStability.Stopped.globalYParity_prod_univ
#check IsingStability.Stopped.singleYBath_opposite
#check IsingStability.Stopped.singleYBath_stationary_plus
#check IsingStability.Stopped.singleYBath_stationary_minus
#check IsingStability.Stopped.singleYBath_signs
#check IsingStability.Stopped.singleYBath_distance
#check IsingStability.Stopped.singleYBath_two_states
#check IsingStability.Stopped.singleYBath_not_unique
#check IsingStability.Stopped.singleYBath_not_mixing
#check IsingStability.Stopped.singleYBath_distance_ge_one
#check IsingStability.Stopped.singleYBath_no_half
#check IsingStability.Stopped.Weighted.referenceGen_at_one
#check IsingStability.Stopped.Weighted.referenceGen_at_zero
#check IsingStability.Stopped.Weighted.endpoint_conserved
#check IsingStability.Stopped.Weighted.endpoint_two_states
#check IsingStability.Stopped.Weighted.endpoint_not_unique
#check IsingStability.Stopped.Weighted.endpoint_not_mixing
#check IsingStability.Stopped.Weighted.endpoint_distance_ge_one
#check IsingStability.Stopped.Weighted.damping_criterion
#check IsingStability.Stopped.Weighted.zero_field_unique_iff
#check IsingStability.Stopped.clockTV_nonneg
#check IsingStability.Stopped.clockTV_zero
#check IsingStability.Stopped.clock_test_sum
#check IsingStability.Stopped.clockTV_test
#check IsingStability.Stopped.clipLayer_sum
#check IsingStability.Stopped.clock_unexposed
#check IsingStability.Stopped.clock_test_forced
#check IsingStability.Stopped.clock_test_gap
#check IsingStability.Stopped.exposure_mean
#check IsingStability.Stopped.clock_support_ends
#check IsingStability.Stopped.clipLayer_gap
#check IsingStability.Stopped.projectJoint_tv
#check IsingStability.Stopped.clockTail_nonneg
#check IsingStability.Stopped.clockTail_mono
#check IsingStability.Stopped.clockTail_tendsto
#check IsingStability.Stopped.clockInclude_depth_bound
#check IsingStability.Stopped.cube_project_tv
#check IsingStability.Stopped.cube_project_tv_explicit
#check IsingStability.Stopped.clockTV_le_one
#check IsingStability.Stopped.CubeWitness.mass_one
#check IsingStability.Stopped.clockDistances_bdd
#check IsingStability.Stopped.clockDiameter_nonneg
#check IsingStability.Stopped.cube_project_le_diameter
#check IsingStability.Stopped.clockDiameter_bound
#check IsingStability.Stopped.clockDiameter_uniform
#check IsingStability.Stopped.clockDiameter_tendsto
#check IsingStability.Stopped.compatible_clock_eq
#check IsingStability.Stopped.compatible_clock_joint_unique
#check IsingStability.Stopped.uInfinity_compatible_unique
#check IsingStability.Stopped.compatible_clock_value
#check IsingStability.Stopped.fixed_time_compatible_iff
#check IsingStability.Stopped.clock_endpoints_cross
#check IsingStability.Stopped.clockCentreValue_mem
#check IsingStability.Stopped.clockCentreValue_compatible
#check IsingStability.Stopped.clock_coupled_pair_unique
#check IsingStability.Stopped.clockCentreValue_eq_limit
#check IsingStability.Stopped.CompatibleCubes.tv_le
#check IsingStability.Stopped.projected_law_tendsto
#check IsingStability.Stopped.unbounded_clock_lifts_iff
#check IsingStability.Stopped.Weighted.allPerturbations_mono
#check IsingStability.Stopped.Weighted.fixed_perturb_mixing
#check IsingStability.Stopped.Weighted.fixed_volume_threshold
#check IsingStability.Stopped.Weighted.fixed_volume_stability
#check IsingStability.Stopped.Weighted.small_size_estimate
#check IsingStability.Stopped.Weighted.criterion_of_large
#check IsingStability.Stopped.Weighted.finite_size_criterion
#check IsingStability.Stopped.Weighted.finite_size_criterion_max
#check IsingStability.Stopped.Weighted.finite_size_criterion_nat
#check IsingStability.Stopped.Weighted.gibbs_time_exists
#check IsingStability.Stopped.Weighted.gibbs_time_decay
#check IsingStability.Stopped.Weighted.reference_diagonal_gen
#check IsingStability.Stopped.Weighted.reference_diagonal_flow
#check IsingStability.Stopped.Weighted.heat_test_bound
#check IsingStability.Stopped.Weighted.heat_gap_le_distance
#check IsingStability.Stopped.Weighted.uTorus_le_distance
#check IsingStability.Stopped.Weighted.gibbs_half_pos
#check IsingStability.Stopped.Weighted.upgrade_sandwich
#check IsingStability.Stopped.Weighted.upgrade_limits
#check IsingStability.Stopped.Weighted.equation_56
#check IsingStability.Stopped.Weighted.eventual_v2_test
#check IsingStability.Stopped.Weighted.empty_family_mixing
#check IsingStability.Stopped.Weighted.log_time_of_stability
#check IsingStability.Stopped.Weighted.upgrade_v2_witness
#check IsingStability.Stopped.Weighted.stability_of_polylog_mixing
#check IsingStability.Stopped.Weighted.stability_from_one_budget
#check IsingStability.Stopped.Weighted.polylog_mixing_iff_stable
#check IsingStability.Stopped.Weighted.log_mixing_iff_stable
#check IsingStability.Stopped.Weighted.range_stability_of_uniform
#check IsingStability.Stopped.Weighted.range_stability_of_budgets
#check IsingStability.Stopped.Weighted.relaxation_v2_witness
#check IsingStability.Stopped.Weighted.stability_of_limit_relaxation
#check IsingStability.Stopped.Weighted.empty_family_gap
#check IsingStability.Stopped.Weighted.limit_rates_of_stability
#check IsingStability.Stopped.Weighted.limit_relaxation_of_stability
#check IsingStability.Stopped.Weighted.limit_relaxation_iff_stable
#check IsingStability.Stopped.Weighted.torus_relaxation_iff_stability
#check IsingStability.Stopped.Weighted.fixed_range_of_weighted
#check IsingStability.Stopped.Weighted.fixed_range_to_log
#check IsingStability.Stopped.Weighted.fixed_range_iff_weighted
#check IsingStability.Stopped.Weighted.finite_volume_equivalences
#check IsingStability.Stopped.Weighted.transfer_characterization
#check IsingStability.Stopped.Weighted.full_torus_characterization
#check IsingStability.Stopped.Weighted.full_torus_marked
#check IsingStability.Stopped.Weighted.rapid_requires_region
#check IsingStability.Stopped.Weighted.positive_bath
#check IsingStability.Stopped.Weighted.corollary_65
#check IsingStability.Stopped.Weighted.size_iff_balanced
#check IsingStability.Stopped.Weighted.uniform_iff_balanced
#check IsingStability.Stopped.Weighted.stable_iff_balanced
#check IsingStability.Stopped.Weighted.range_iff_balanced
#check IsingStability.Stopped.Weighted.poly_iff_balanced
#check IsingStability.Stopped.Weighted.balanced_conclusions

namespace IsingStability.Stopped.Weighted
section
variable {d L : ℕ} (hd : 0 < d) (hl : 3 ≤ L) (J h β κ p βc : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (hp : 0 ≤ p) (hp' : p ≤ 1)

example (hα : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) :
    @BathConclusions p ⟨p,rfl,hp,hp'⟩ d J h β κ (2*κ + 2*min p (1-p)*rateFloor d J h β) :=
  corollary_65 hd J h β κ p hJ hb hk hp hp' hα

example : @BathConclusions 0 ⟨0,rfl,le_rfl,zero_le_one⟩ d J h β 1 2 := by
  simpa using corollary_65 hd J h β 1 0 hJ hb zero_le_one le_rfl zero_le_one (by norm_num)

variable {p₀ : ℝ} [bath : Bath p₀] (hα : 0 < dephasingRate d J h β κ)

example : 0 ≤ weight ∧ weight ≤ 1 := ⟨weight_nonneg,weight_le_one⟩

example : 0 < dephasingRate d J h β κ ↔ 0 < κ ∨ (0 < bath.p ∧ bath.p < 1) :=
  damping_criterion d J h β κ hk

example : Damped κ ↔ 0 < dephasingRate d J h β κ := damped_iff d J h β κ hk

example (i : TorusSite d L) : IsGKLS (torusSiteGen J h β κ i) :=
  torusSiteGen_gkls J h β κ hk i

example (i : TorusSite d L) (f : Spin (TorusSite d L) → ℂ) :
    observableDual (torusSiteGen J h β κ i) (Matrix.diagonal f) =
      Matrix.diagonal (fun σ => isingRate β (torusLoss J h i σ) •
        (f (fullFlip i σ) - f σ)) := torusSite_diagonal J h β κ i f

example (i : TorusSite d L) :
    ∃ D : EndBlock (Spin {k // k ∈ closedNbr i}),
      IsGKLS D ∧ torusSiteGen J h β κ i = onSupport (fun k => k ∈ closedNbr i) D :=
  torusSiteGen_local J h β κ hk i

example : StationaryState (referenceGen d L J h β κ) (torusGibbs d L J h β) :=
  gibbs_stationary hl J h β κ hk

example (R b : ℕ) (hsize : 2*R+3 ≤ b) (T H : ℝ) (ht : 1 ≤ T) (hH : 0 < H)
    (hr : (R : ℝ) = originalSlope d κ H * T)
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + 6 * Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4) :
    CriterionConclusion d R J h β κ H T (originalThreshold d R κ H T) :=
  (positive_bath hd J h β κ hJ hb hk hα).finite R b hsize T ht H hH hr htest

example : HasPolyTime d (gibbsHalfTime d J h β κ) ↔ StableForAllBudgets d J h β κ :=
  (positive_bath hd J h β κ hJ hb hk hα).upgrade

example : GapRelaxation (uInfinity d J h β) ↔ HasPolyTime d (gibbsHalfTime d J h β κ) :=
  (positive_bath hd J h β κ hJ hb hk hα).dynamical.1

example (g : ℝ → ℝ) (hg : IsingStability.Stopped.FullTorusCharacterization d J h β βc κ g) :
    FullTorusCharacterization d J h β βc κ g :=
  (positive_bath hd J h β κ hJ hb hk hα).main βc g hg

example (hs : 2 ≤ d → MSWInput d (βc*J)) (ht : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    IsingRegion d h β βc := rapid_requires_region hd J h β βc κ hJ hb hk hα hs ht

example (hs : 2 ≤ d → MSWInput d (βc*J)) (hcd : CDRInput d)
    (hm : MOWeakInput d) (hz : MOSubcriticalInput d J βc) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  full_torus_characterization hd J h β βc κ hJ hb hk hα hs hcd hm hz

example : referenceGen d L J h β κ = IsingStability.Stopped.referenceGen d L J h β κ ↔
    bath.p = 1/2 ∨ Nonresonant d J h := referenceGen_eq_balanced_iff J h β κ d hl

example (hn : Nonresonant d J h) :
    BathConclusions d J h β 0 (IsingStability.Stopped.dephasingRate d J h β 0) :=
  balanced_conclusions J h β 0 (.inr hn) hd hJ.le hb le_rfl

example (hr : ¬ Nonresonant d J h) (i : TorusSite d L) :
    ∃ σ τ : Spin (TorusSite d L), σ i ≠ τ i ∧ torusLoss J h i σ = torusLoss J h i τ :=
  torusLoss_collision hl hr i

example (h1 : bath.p = 1) : referenceGen d L J 0 β 0 = singleBathGen d L J β :=
  referenceGen_at_one d L J β h1

example (h0 : bath.p = 0) : referenceGen d L J 0 β 0 = singleYBathGen d L J β :=
  referenceGen_at_zero d L J β h0

example : observableDual (singleBathGen d L J β) (globalParity d L) = 0 :=
  singleBath_conserved hl J β d

example : observableDual (singleYBathGen d L J β) (globalYParity d L) = 0 :=
  singleYBath_conserved hl J β d

example (he : bath.p = 0 ∨ bath.p = 1) :
    ∃ ρ σ, StationaryState (referenceGen d L J 0 β 0) ρ ∧
      StationaryState (referenceGen d L J 0 β 0) σ ∧ ρ ≠ σ ∧ ρ * σ = 0 ∧ traceNorm (ρ-σ) = 2 :=
  endpoint_two_states d hl J β he

example : (∃! ρ, StationaryState (referenceGen d L J 0 β κ) ρ) ↔
    0 < dephasingRate d J 0 β κ := zero_field_unique_iff d hl J β κ hJ.le hb hk

example (t : ℝ) (ht : 0 ≤ t) (R : ℕ) :
    Tendsto (clockDiameter d R J h β t) atTop (𝓝 0) :=
  clockDiameter_tendsto hd R J h β t ht

example (T : ℝ) (R : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ S, N ≤ S → ∀ J' h' β' t : ℝ, 0 ≤ t → t ≤ T →
      clockDiameter d R J' h' β' t S < ε := clockDiameter_uniform hd R T he

example (t : ℝ) (ht : 0 ≤ t) :
    ∃! a : ℝ × CubeLaws d J h β, CompatibleCubes d J h β t a.1 a.2 :=
  clock_coupled_pair_unique hd J h β t ht

example (t : ℝ) (ht : 0 ≤ t) :
    ∃! q, CompatibleCubes d J h β t (uInfinity d J h β t) q :=
  uInfinity_compatible_unique hd J h β hJ.le hb t ht

example (t : ℝ) (ht : 0 ≤ t) :
    clockCentreValue d J h β t = uInfinity d J h β t :=
  clockCentreValue_eq_limit hd J h β hJ.le hb t ht

example (t y : ℝ) (ht : 0 ≤ t) (R : ℕ) (q : CubeLaws d J h β)
    (hq : CompatibleCubes d J h β t y q) (v : ClockJoint (ClockCube d R) (clockBins d J h β)) :
    UnboundedClockLifts d R J h β t v ↔ v = q R :=
  unbounded_clock_lifts_iff hd ht hq R v

end
end IsingStability.Stopped.Weighted
