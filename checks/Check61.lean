import WindowCylinder
import DoubledGap

open IsingStability.Stopped Filter Topology
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

#print IsingStability.Stopped.strictHalfTime
#print IsingStability.Stopped.LimitTimeBound
#print IsingStability.Stopped.activeSites
#print IsingStability.Stopped.ballRestriction
#print IsingStability.Stopped.regionSubsystem
#print IsingStability.Stopped.UniformRestrictionMixing
#print IsingStability.Stopped.RangeBound
#print IsingStability.Stopped.StrengthBound
#print IsingStability.Stopped.RangeStability
#print IsingStability.Stopped.FixedRangeMixing
#print IsingStability.Stopped.PairComparison
#print IsingStability.Stopped.clockMismatch
#print IsingStability.Stopped.sideGap
#print IsingStability.Stopped.uInfinity
#print IsingStability.Stopped.GapRelaxation
#print IsingStability.Stopped.localHistory
#print IsingStability.Stopped.LocalResponse
#print IsingStability.Stopped.MarkedWindow
#print IsingStability.Stopped.MarkedClockInput
#print IsingStability.Stopped.finiteGraphic
#print IsingStability.Stopped.cylinderResponse
#check IsingStability.Stopped.isState_relabel
#check IsingStability.Stopped.traceNorm_relabel
#check IsingStability.Stopped.mixingDistance_relabel
#check IsingStability.Stopped.limitTimeBound_relabel
#check IsingStability.Stopped.clockSite_hit
#check IsingStability.Stopped.clockSite_iff
#check IsingStability.Stopped.clock_mean
#check IsingStability.Stopped.heatRun_snoc
#check IsingStability.Stopped.clockRun_snoc
#check IsingStability.Stopped.projected_mean
#check IsingStability.Stopped.projected_event
#check IsingStability.Stopped.projected_event_limit
#check IsingStability.Stopped.clockRun_skip
#check IsingStability.Stopped.clockMismatch_step
#check IsingStability.Stopped.local_escape_binomial
#check IsingStability.Stopped.mismatch_binomial
#check IsingStability.Stopped.clock_event_gap
#check IsingStability.Stopped.heatGap_compare
#check IsingStability.Stopped.half_budget_slope
#check IsingStability.Stopped.doubled_gap_eq
#check IsingStability.Stopped.doubled_gap_valid
#check IsingStability.Stopped.short_slope_two
#check IsingStability.Stopped.doubled_gap_two
#check IsingStability.Stopped.doubled_sparse_quantum_iff
#check IsingStability.Stopped.doubled_sparse_classical_iff
#check IsingStability.Stopped.doubled_dimension_alternative
#check IsingStability.Stopped.torus_depth_le_diameter
#check IsingStability.Stopped.geoBall_all_of_diameter
#check IsingStability.Stopped.range_bound_iff_walk
#check IsingStability.Stopped.range_support_subset
#check IsingStability.Stopped.range_card_floor
#check IsingStability.Stopped.range_card_le
#check IsingStability.Stopped.mem_activeSites
#check IsingStability.Stopped.activeSites_univ
#check IsingStability.Stopped.torusSiteGen_state_split
#check IsingStability.Stopped.ballRestriction_gkls
#check IsingStability.Stopped.ballRestriction_univ
#check IsingStability.Stopped.ballRestriction_full
#check IsingStability.Stopped.liftRegion_Z
#check IsingStability.Stopped.regionLoss_restrict
#check IsingStability.Stopped.activeGenerator_gkls
#check IsingStability.Stopped.liftRegion_active
#check IsingStability.Stopped.regionSubsystem_gkls
#check IsingStability.Stopped.ballRestriction_eq_onSupport
#check IsingStability.Stopped.supportPatch_univ
#check IsingStability.Stopped.onSupport_univ
#check IsingStability.Stopped.regionSubsystem_univ
#check IsingStability.Stopped.limitTimeBound_univ
#check IsingStability.Stopped.weight_bound_of_card
#check IsingStability.Stopped.weight_bound_of_range
#check IsingStability.Stopped.perturb_weight_of_range
#check IsingStability.Stopped.range_stability_of_uniform
#check IsingStability.Stopped.range_stability_of_budgets
#check IsingStability.Stopped.closed_time_le_strict
#check IsingStability.Stopped.full_limit_is_gibbs
#check IsingStability.Stopped.full_limit_distance
#check IsingStability.Stopped.full_closed_le_strict
#check IsingStability.Stopped.full_time_of_ball_limit
#check IsingStability.Stopped.admissible_full_radius
#check IsingStability.Stopped.full_profile_of_restrictions
#check IsingStability.Stopped.polylog_of_uniform_restrictions
#check IsingStability.Stopped.weighted_stability_of_restrictions
#check IsingStability.Stopped.stability_of_uniform_restrictions
#check IsingStability.Stopped.thermo_core_volume
#check IsingStability.Stopped.thermo_box_succ
#check IsingStability.Stopped.thermo_core_slack
#check IsingStability.Stopped.thermo_max_test
#check IsingStability.Stopped.thermo_errors
#check IsingStability.Stopped.sideGap_eq
#check IsingStability.Stopped.speedTerm_tendsto_zero
#check IsingStability.Stopped.uInfinity_zero
#check IsingStability.Stopped.sideGap_compare
#check IsingStability.Stopped.sideGap_cauchy
#check IsingStability.Stopped.sideGap_tendsto
#check IsingStability.Stopped.uInfinity_mem
#check IsingStability.Stopped.uInfinity_bound
#check IsingStability.Stopped.uInfinity_theta
#check IsingStability.Stopped.gapCoupling_error
#check IsingStability.Stopped.sideGap_diagonal_limit
#check IsingStability.Stopped.uInfinity_identification
#check IsingStability.Stopped.graphical_fixed_time
#check IsingStability.Stopped.speedTerm_time_mono
#check IsingStability.Stopped.uTorus_continuous
#check IsingStability.Stopped.sideGap_uniform
#check IsingStability.Stopped.uInfinity_continuousOn_segment
#check IsingStability.Stopped.uInfinity_continuousOn
#check IsingStability.Stopped.limit_exponential_test
#check IsingStability.Stopped.finite_test_of_limit
#check IsingStability.Stopped.relaxation_v2_witness
#check IsingStability.Stopped.stability_of_limit_relaxation
#check IsingStability.Stopped.stability_of_graphical_relaxation
#check IsingStability.Stopped.thermo_diagonal_error
#check IsingStability.Stopped.thermo_sparse_witness
#check IsingStability.Stopped.stability_of_sparse_relaxation
#check IsingStability.Stopped.stability_of_endpoint_relaxation
#check IsingStability.Stopped.eventual_limit_obstruction
#check IsingStability.Stopped.thermoSlope_pos
#check IsingStability.Stopped.thermo_tail
#check IsingStability.Stopped.thermo_window
#check IsingStability.Stopped.affine_exp_bound
#check IsingStability.Stopped.thermo_volume_bound
#check IsingStability.Stopped.thermoPrefactor_pos
#check IsingStability.Stopped.thermo_rate_transfer
#check IsingStability.Stopped.empty_family_gap
#check IsingStability.Stopped.limit_rates_of_stability
#check IsingStability.Stopped.limit_relaxation_of_stability
#check IsingStability.Stopped.limit_relaxation_iff_stable
#check IsingStability.Stopped.graphical_relaxation_iff_stable
#check IsingStability.Stopped.gap_power_decay
#check IsingStability.Stopped.endpoint_decay_of_stability
#check IsingStability.Stopped.endpoint_relaxation_iff_stable
#check IsingStability.Stopped.sparse_relaxation_iff_stable
#check IsingStability.Stopped.power_decay_iff_stable
#check IsingStability.Stopped.sparse_time_iff_exponential
#check IsingStability.Stopped.relaxation_alternative
#check IsingStability.Stopped.comparison_prob_of_local
#check IsingStability.Stopped.pair_clock_bound
#check IsingStability.Stopped.torus_pair_comparison
#check IsingStability.Stopped.pair_clock_extra
#check IsingStability.Stopped.localHistory_snoc
#check IsingStability.Stopped.periodic_history
#check IsingStability.Stopped.exterior_step
#check IsingStability.Stopped.exterior_binomial
#check IsingStability.Stopped.response_discrepancy
#check IsingStability.Stopped.response_error
#check IsingStability.Stopped.poisson_weight_nonneg
#check IsingStability.Stopped.poisson_weight_sum
#check IsingStability.Stopped.poisson_operator_sum
#check IsingStability.Stopped.poisson_heat_observable
#check IsingStability.Stopped.heat_event_power
#check IsingStability.Stopped.poisson_heat_gap
#check IsingStability.Stopped.poisson_choose_shift
#check IsingStability.Stopped.poisson_choose
#check IsingStability.Stopped.poisson_forward_moment
#check IsingStability.Stopped.poisson_moment
#check IsingStability.Stopped.poisson_gap_bound
#check IsingStability.Stopped.marked_window_compare
#check IsingStability.Stopped.torus_limit
#check IsingStability.Stopped.torus_uniform_limit
#check IsingStability.Stopped.fixed_time_comparison
#check IsingStability.Stopped.fixed_time_improved
#check IsingStability.Stopped.fixed_time_extra
#check IsingStability.Stopped.sparse_time_iff_relaxation
#check IsingStability.Stopped.torus_relaxation_iff_stability
#check IsingStability.Stopped.stability_of_classical_relaxation
#check IsingStability.Stopped.torus_power_iff_stability
#check IsingStability.Stopped.arbitrary_log_scale
#check IsingStability.Stopped.fixed_range_of_weighted
#check IsingStability.Stopped.fixed_range_to_log
#check IsingStability.Stopped.fixed_range_iff_weighted
#check IsingStability.Stopped.finite_volume_equivalences
#check IsingStability.Stopped.window_comparison
#check IsingStability.Stopped.window_limit
#check IsingStability.Stopped.marked_identification
#check IsingStability.Stopped.marked_fixed_time
#check IsingStability.Stopped.marked_relaxation_iff_stable
#check IsingStability.Stopped.marked_stability
#check IsingStability.Stopped.cylinder_local
#check IsingStability.Stopped.response_series
#check IsingStability.Stopped.cylinder_window
#check IsingStability.Stopped.finite_graphic_limit

example : 2 * gapConstant 2 = Real.log 2 / 344 := doubled_gap_two

example : shortSlope 2 (1/2) = 85 := by
  have h := half_budget_slope 2
  rw [short_slope_two] at h
  omega

example : 2*(shortSlope 2 (1/2):ℝ)*2*(2*gapConstant 2) < Real.log 2 :=
  (doubled_gap_valid (by decide : 0 < 2)).2

example (x : TorusSite 2 5) : geoBall x 5 = Finset.univ :=
  geoBall_all_of_diameter x (by decide)

example (R₀ : ℝ) :
    ∃ R : ℕ, R₀ < R ∧ 2*(3/2) < R ∧ ∀ x : TorusSite 2 3, geoBall x R = Finset.univ :=
  admissible_full_radius 2 3 R₀

example (D : ℝ → ℝ) (h : Tendsto D atTop (𝓝 0)) :
    sInf {t | 0 ≤ t ∧ D t ≤ 1/2} ≤ strictHalfTime D :=
  closed_time_le_strict D _ (by norm_num) h

example : poissonWeight 0 0 = 1 := by norm_num [poissonWeight]

example (k : ℕ) (r t : ℝ) (hr : 0 < r) :
    HasSum (fun n => poissonWeight (r*t) n * speedBin 4 true n (k+1) (1/r))
      ((((4:ℕ):ℝ)*t)^(k+1)/((k+1).factorial:ℝ)/((4:ℕ):ℝ)) :=
  poisson_moment 4 (k+1) (by omega) (by decide) r t hr

variable {d : ℕ} {J h β κ : ℝ}

example (hk : 0 ≤ κ) (x : TorusSite 2 3) :
    IsGKLS (regionSubsystem J h β κ (geoBall x 0)) :=
  regionSubsystem_gkls J h β κ _ hk

example (hu : UniformRestrictionMixing 2 J h β κ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    RangeStability 2 J h β κ (1/2) 1 :=
  stability_of_uniform_restrictions J h β κ hJ hβ hk hu (by decide) _ _
    (by norm_num) zero_lt_one

example (hu : UniformRestrictionMixing 2 J h β κ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    UniformStability 2 J h β κ 100 :=
  weighted_stability_of_restrictions J h β κ hJ hβ hk hu (by decide) _ (by norm_num)

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    PairComparison d J h β := torus_pair_comparison hd J h β hJ hβ

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    |uTorus d 3 le_rfl J h β t - uInfinity d J h β t| ≤ t := by
  simpa using fixed_time_extra hd J h β hJ hβ t ht 0 3 le_rfl

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) (R : ℕ) :
    |uTorus d (2*R+3) (by omega) J h β t - uTorus d (2*R+4) (by omega) J h β t| ≤
      speedTerm d (R+1) t / (↑(2*d) : ℝ) :=
  pair_clock_extra hd J h β hJ hβ t ht R le_rfl (by omega)

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (T : ℝ) :
    TendstoUniformlyOn (fun b t => sideGap d J h β t b) (uInfinity d J h β)
      atTop (Set.Icc 0 T) := (torus_uniform_limit hd J h β hJ hβ T).1

example (d : ℕ) (J h β : ℝ) : uInfinity d J h β 0 = 1 := uInfinity_zero _ _ _ _

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun R => finiteGraphic d J h β true t R - finiteGraphic d J h β false t R)
      atTop (𝓝 0) := by
  simpa only [sub_self] using (finite_graphic_limit hd J h β hJ hβ true t ht).sub
    (finite_graphic_limit hd J h β hJ hβ false t ht)

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (g : ℝ → ℝ)
    (hg : MarkedClockInput d J h β g) : g 0 = 1 :=
  (marked_identification hd J h β hJ hβ g hg _ le_rfl).trans (uInfinity_zero _ _ _ _)

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (g : ℝ → ℝ)
    (hg : MarkedClockInput d J h β g) (he : GapRelaxation g) :
    StableForAllBudgets d J h β 0 := marked_stability hd J h β hJ hβ g hg _ le_rfl he

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ :=
  (finite_volume_equivalences J h β κ hd hJ hβ hk).2

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hs : FixedRangeMixing d J h β κ) :
    Tendsto (fun n : ℕ => (n:ℝ)^d * uInfinity d J h β n) atTop (𝓝 0) :=
  (torus_power_iff_stability hd J h β hJ hβ κ hk).mpr
    ((fixed_range_iff_weighted J h β κ hd hJ hβ hk).mp hs)

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      4*(2*(shortSlope d 1:ℝ))^d * (n:ℝ)^d * uInfinity d J h β n ≤ 1) :
    StableForAllBudgets d J h β κ :=
  stability_of_classical_relaxation hd J h β hJ hβ κ hk
    ((sparse_time_iff_relaxation hd J h β hJ hβ).mp hf)

