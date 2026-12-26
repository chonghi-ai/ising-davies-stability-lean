import SolvableClocks
import ClockLawWidth
import FrozenMarkov
import SparseLiminf

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.scaledGapLiminfLE
#print IsingStability.Stopped.sparseTimeCutoff
#print IsingStability.Stopped.spinContrast
#print IsingStability.Stopped.GapRelaxation
#print IsingStability.Stopped.influenceMax
#print IsingStability.Stopped.influenceRate
#print IsingStability.Stopped.frozenWorst
#print IsingStability.Stopped.frozenTV
#print IsingStability.Stopped.frozenProb
#print IsingStability.Stopped.frozenGibbs
#print IsingStability.Stopped.SiteClockWindow
#print IsingStability.Stopped.SiteClockInput
#print IsingStability.Stopped.ClockMarginals
#print IsingStability.Stopped.ClockSupport
#print IsingStability.Stopped.ExchangeableClockLaw
#print IsingStability.Stopped.MarkedClockInput
#check IsingStability.Stopped.heatQ_spin
#check IsingStability.Stopped.spinContrast_spin
#check IsingStability.Stopped.spinContrast_deriv
#check IsingStability.Stopped.spin_rate_solution
#check IsingStability.Stopped.clockProfile_perm
#check IsingStability.Stopped.clockProfile_reorder
#check IsingStability.Stopped.clockProfile_sum
#check IsingStability.Stopped.clockProfile_factorial
#check IsingStability.Stopped.uInfinity_of_constant_sides
#check IsingStability.Stopped.heatQ_zero_beta
#check IsingStability.Stopped.uTorus_zero_beta
#check IsingStability.Stopped.uInfinity_zero_beta
#check IsingStability.Stopped.zero_beta_relaxation
#check IsingStability.Stopped.zero_beta_stability
#check IsingStability.Stopped.zero_beta_marked
#check IsingStability.Stopped.clockCell_le_iff
#check IsingStability.Stopped.clockCell_partition
#check IsingStability.Stopped.rawHistory_iff_local
#check IsingStability.Stopped.two_spin_mean
#check IsingStability.Stopped.heatQ_chain
#check IsingStability.Stopped.uTorus_chain
#check IsingStability.Stopped.chain_rate_pos
#check IsingStability.Stopped.uInfinity_chain
#check IsingStability.Stopped.chain_relaxation
#check IsingStability.Stopped.chain_stability
#check IsingStability.Stopped.chain_marked
#check IsingStability.Stopped.orderedClock_profile
#check IsingStability.Stopped.exchangeableClock_iff
#check IsingStability.Stopped.orderedClock_superpose
#check IsingStability.Stopped.heat_compare_tests
#check IsingStability.Stopped.heat_order
#check IsingStability.Stopped.spinContrast_nonneg
#check IsingStability.Stopped.clockStates_free
#check IsingStability.Stopped.clockStates_snoc
#check IsingStability.Stopped.clockTest_eval
#check IsingStability.Stopped.netSpin_diff
#check IsingStability.Stopped.netSpin_generator
#check IsingStability.Stopped.netSpin_drift
#check IsingStability.Stopped.netSpin_contrast
#check IsingStability.Stopped.netSpin_start
#check IsingStability.Stopped.netSpin_decay
#check IsingStability.Stopped.clockState_one
#check IsingStability.Stopped.clockState_power
#check IsingStability.Stopped.netSpin_test
#check IsingStability.Stopped.heat_test_oscillation
#check IsingStability.Stopped.clockState_poisson
#check IsingStability.Stopped.clockState_cylinder
#check IsingStability.Stopped.clockDiff_power
#check IsingStability.Stopped.clockDiff_poisson
#check IsingStability.Stopped.frozenProb_mem
#check IsingStability.Stopped.frozenPartition_pos
#check IsingStability.Stopped.frozenGibbs_pos
#check IsingStability.Stopped.frozenGibbs_nonneg
#check IsingStability.Stopped.frozenGibbs_sum
#check IsingStability.Stopped.frozenPatch_flip
#check IsingStability.Stopped.frozen_heatQ_apply
#check IsingStability.Stopped.frozenRate_balance
#check IsingStability.Stopped.frozenGibbs_generator
#check IsingStability.Stopped.frozenGibbs_stationary
#check IsingStability.Stopped.clockEncode_injective
#check IsingStability.Stopped.clockEncode_outside
#check IsingStability.Stopped.clockEncode_mass
#check IsingStability.Stopped.clockEncode_average
#check IsingStability.Stopped.clockEncode_normalized
#check IsingStability.Stopped.frozenKernel_test
#check IsingStability.Stopped.frozenTV_attains
#check IsingStability.Stopped.frozenTV_le
#check IsingStability.Stopped.frozenWorst_le
#check IsingStability.Stopped.frozenTV_le_worst
#check IsingStability.Stopped.terminalEvent_bounds
#check IsingStability.Stopped.terminalMoment_bounds
#check IsingStability.Stopped.terminalRatio_eq
#check IsingStability.Stopped.terminalRatio_bounds
#check IsingStability.Stopped.terminalRatio_forced
#check IsingStability.Stopped.spin_flip_const
#check IsingStability.Stopped.frozenField_active
#check IsingStability.Stopped.frozenField_of_boundary
#check IsingStability.Stopped.frozen_graphField_eq
#check IsingStability.Stopped.frozenProb_of_field
#check IsingStability.Stopped.frozenKernel_of_field
#check IsingStability.Stopped.frozenEnergy_shift
#check IsingStability.Stopped.frozenGibbs_of_field
#check IsingStability.Stopped.frozenTV_of_field
#check IsingStability.Stopped.frozenTV_of_boundary
#check IsingStability.Stopped.frozenWorst_boundary
#check IsingStability.Stopped.clockMarginals_iff
#check IsingStability.Stopped.clockJoint_normalized
#check IsingStability.Stopped.clockJointAt_encode
#check IsingStability.Stopped.clockJointAt_law
#check IsingStability.Stopped.clockConditional_local
#check IsingStability.Stopped.siteClock_window
#check IsingStability.Stopped.influence_tanh_nonneg
#check IsingStability.Stopped.influence_cosh_le
#check IsingStability.Stopped.fieldJump_eq
#check IsingStability.Stopped.fieldJump_antitone
#check IsingStability.Stopped.fieldJump_center
#check IsingStability.Stopped.fieldJump_next
#check IsingStability.Stopped.influence_plane_iff
#check IsingStability.Stopped.siteClock_marked
#check IsingStability.Stopped.siteClock_identification
#check IsingStability.Stopped.influenceStep_eq
#check IsingStability.Stopped.influenceStep_nonneg
#check IsingStability.Stopped.influenceMax_nonneg
#check IsingStability.Stopped.influenceStep_le
#check IsingStability.Stopped.influenceMax_bound
#check IsingStability.Stopped.influenceMax_attained
#check IsingStability.Stopped.influenceMax_le
#check IsingStability.Stopped.odd_field_abs
#check IsingStability.Stopped.influenceMax_zero
#check IsingStability.Stopped.plusProbCount_le
#check IsingStability.Stopped.plusProbCount_abs
#check IsingStability.Stopped.markedWindow_mix
#check IsingStability.Stopped.markedWindow_of_between
#check IsingStability.Stopped.plusCount_as_sum
#check IsingStability.Stopped.plusCount_bound
#check IsingStability.Stopped.plusCount_spinSign
#check IsingStability.Stopped.graphProb_count
#check IsingStability.Stopped.graph_influence_max
#check IsingStability.Stopped.torus_influence_max
#check IsingStability.Stopped.torus_influence
#check IsingStability.Stopped.torus_influence_zero
#check IsingStability.Stopped.influence_line_rate
#check IsingStability.Stopped.influence_line_lt_one
#check IsingStability.Stopped.influence_plane_lt_one
#check IsingStability.Stopped.response_witnesses
#check IsingStability.Stopped.response_atoms
#check IsingStability.Stopped.torusNbr_sum
#check IsingStability.Stopped.torus_influence_sum
#check IsingStability.Stopped.frozenProb_mono
#check IsingStability.Stopped.frozen_disagreement_sum
#check IsingStability.Stopped.frozen_influence_sum
#check IsingStability.Stopped.joint_of_window
#check IsingStability.Stopped.markedWindow_iff_siteClock
#check IsingStability.Stopped.markedClock_iff_siteClock
#check IsingStability.Stopped.fullFlip_indicator_sum
#check IsingStability.Stopped.plusCount_flip_witness
#check IsingStability.Stopped.torus_influence_sharp
#check IsingStability.Stopped.cylinder_response_bounds
#check IsingStability.Stopped.markedWindow_between
#check IsingStability.Stopped.siteClockWindow_iff_between
#check IsingStability.Stopped.frozen_influence_decay
#check IsingStability.Stopped.region_influence_decay
#check IsingStability.Stopped.torus_influence_decay
#check IsingStability.Stopped.single_neighbour_influence
#check IsingStability.Stopped.limit_influence_decay
#check IsingStability.Stopped.influence_relaxation
#check IsingStability.Stopped.influence_stability
#check IsingStability.Stopped.plane_influence_stability
#check IsingStability.Stopped.chain_attains_influence
#check IsingStability.Stopped.projected_history
#check IsingStability.Stopped.projected_cylinder_bounds
#check IsingStability.Stopped.projected_cylinder_sandwich
#check IsingStability.Stopped.finiteGraphic_torus
#check IsingStability.Stopped.finiteGraphic_sandwich
#check IsingStability.Stopped.uInfinity_siteClock
#check IsingStability.Stopped.uInfinity_markedClock
#check IsingStability.Stopped.markedClock_iff_limit
#check IsingStability.Stopped.siteClock_iff_limit
#check IsingStability.Stopped.siteClock_iff_cylinders
#check IsingStability.Stopped.clockResponse_width
#check IsingStability.Stopped.markedWindow_width
#check IsingStability.Stopped.finiteGraphic_width
#check IsingStability.Stopped.heat_observable_bounds
#check IsingStability.Stopped.frozenKernel_mem
#check IsingStability.Stopped.frozenKernel_sum
#check IsingStability.Stopped.frozenKernel_add
#check IsingStability.Stopped.frozenKernel_gibbs
#check IsingStability.Stopped.frozen_square_identity
#check IsingStability.Stopped.frozenGibbs_unique_generator
#check IsingStability.Stopped.frozenGibbs_unique
#check IsingStability.Stopped.siteClock_zero_beta_iff
#check IsingStability.Stopped.siteClock_chain_iff
#check IsingStability.Stopped.sparse_time_factor_pos
#check IsingStability.Stopped.cutoff_lt_half_budget
#check IsingStability.Stopped.sparse_time_cutoffs_two
#check IsingStability.Stopped.sparse_cutoff_iff_relaxation
#check IsingStability.Stopped.sparse_liminf_iff_relaxation
#check IsingStability.Stopped.sparse_liminf_iff_stability
#check IsingStability.Stopped.sparse_liminf_obstruction

variable {d L b : ℕ} (hd : 0 < d) (hL : 3 ≤ L) (hb : 3 ≤ b)
    (J h β κ t : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (ht : 0 ≤ t)

example : uTorus d b hb J h 0 t = Real.exp (-t) := uTorus_zero_beta d hb J h t

example : uTorus 1 3 (by decide) J 0 β t = Real.exp (-(1-Real.tanh (2*β*J))*t) :=
  uTorus_chain (by decide) J β t

example : uInfinity d J h 0 t = Real.exp (-t) := uInfinity_zero_beta hd J h hJ t ht

example : uInfinity 1 J 0 β t = Real.exp (-(1-Real.tanh (2*β*J))*t) :=
  uInfinity_chain J β hJ hβ t ht

example : uInfinity 1 J 0 β 0 = 1 := by
  rw [uInfinity_chain J β hJ hβ 0 le_rfl,mul_zero,Real.exp_zero]

example : StableForAllBudgets d J h 0 κ := zero_beta_stability hd J h κ hJ hk

example : StableForAllBudgets 1 J 0 β κ := chain_stability J β κ hJ hβ hk

example : StableForAllBudgets 1 J 0 β 0 := chain_stability J β 0 hJ hβ le_rfl

example : 0 < 1-Real.tanh (2*β*J) := chain_rate_pos J β

example : influenceMax d J h β ≤ Real.tanh (β*J) :=
  influenceMax_le d J h β hJ hβ

example : influenceMax d J 0 β = Real.tanh (2*β*J)/2 :=
  influenceMax_zero hd J β hJ hβ

example : 4 * influenceMax 2 J 0 β < 1 ↔ β*J < Real.log 3 / 4 :=
  influence_plane_lt_one J β hJ hβ

example (hc : β*J = Real.log 3 / 4) : ¬4 * influenceMax 2 J 0 β < 1 := by
  rw [influence_plane_lt_one J β hJ hβ, hc]
  exact lt_irrefl _

example (hc : β*J < Real.log 3 / 4) : StableForAllBudgets 2 J 0 β κ :=
  plane_influence_stability J β hJ hβ hc κ hk

example (A : Finset (TorusSite d L)) :
    frozenWorst J h β A t ≤ ((activeSites A).card:ℝ)*Real.exp (-influenceRate d J h β*t) :=
  region_influence_decay J h β hJ hβ hL A t ht

example (A : Finset (TorusSite d L)) (ha : activeSites A = ∅) : frozenWorst J h β A t ≤ 0 := by
  simpa [ha] using region_influence_decay J h β hJ hβ hL A t ht

example : uTorus d b hb J h β t ≤ Real.exp (-influenceRate d J h β*t) :=
  torus_influence_decay J h β hJ hβ d hb t ht

example : uInfinity d J h β t ≤ Real.exp (-influenceRate d J h β*t) :=
  limit_influence_decay J h β hJ hβ hd t ht

example : uTorus 1 b hb J 0 β t = Real.exp (-influenceRate 1 J 0 β*t) :=
  chain_attains_influence J β hJ hβ hb t

example : MarkedClockInput d J h β (uInfinity d J h β) :=
  uInfinity_markedClock hd J h β hJ hβ

example : SiteClockInput d J h β (uInfinity d J h β) := uInfinity_siteClock hd J h β hJ hβ

example : SiteClockInput d J h 0 (fun u => Real.exp (-u)) :=
  (siteClock_zero_beta_iff hd J h hJ _).mpr (fun _ _ => rfl)

example : SiteClockInput 1 J 0 β (fun u => Real.exp (-(1-Real.tanh (2*β*J))*u)) :=
  (siteClock_chain_iff J β hJ hβ _).mpr (fun _ _ => rfl)

example (g : ℝ → ℝ) : MarkedClockInput d J h β g ↔ SiteClockInput d J h β g :=
  markedClock_iff_siteClock d J h β g

example (g : ℝ → ℝ) : SiteClockInput d J h β g ↔ ∀ u, 0 ≤ u → g u = uInfinity d J h β u :=
  siteClock_iff_limit hd J h β hJ hβ g

example (R : ℕ) (hr : 1 ≤ R) : finiteGraphic d J h β false t R ≤ uInfinity d J h β t ∧
    uInfinity d J h β t ≤ finiteGraphic d J h β true t R :=
  finiteGraphic_sandwich hd J h β hJ hβ t ht R hr

example (R : ℕ) : finiteGraphic d J h β true t R - finiteGraphic d J h β false t R ≤
    (2*(d:ℝ))^R * t^(R+1) / ((R+1).factorial:ℝ) :=
  finiteGraphic_width hd J h β t ht R

example : scaledGapLiminfLE d (uInfinity d J h β) (sparseTimeCutoff d 1) ↔
    StableForAllBudgets d J h β κ := sparse_liminf_iff_stability hd J h β hJ hβ κ hk

example : scaledGapLiminfLE 2 (uInfinity 2 J h β) (1/118336) ↔
    GapRelaxation (uInfinity 2 J h β) := by
  rw [← sparse_time_cutoffs_two.1]
  exact sparse_liminf_iff_relaxation (by decide) J h β hJ hβ

example (hf : ¬ GapRelaxation (uInfinity 2 J h β)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1/115600 < (n:ℝ)^2 * uInfinity 2 J h β n := by
  rw [← sparse_time_cutoffs_two.2]
  exact (sparse_liminf_obstruction (by decide) J h β hJ hβ hf).2

