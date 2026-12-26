import BathAmplitude
import ClockMeasureEnrich
import ClockMeasureSeed
import ClockMeasureDraw
import ClockMeasureLimits
import ClockMeasureRational
import ClockMeasureCuts
import ClockMeasureApprox
import ClockMeasureInvariant
import ClockMeasureSandwich
import ClockMeasureFinite
import ClockMeasureCube
import ClockMeasureJoint
import ClockMeasureProcess
import ClockMeasureMixed
import CoverScale
import CoverScaleLine
import CoverScaleWindow
import CoverScaleFast
import CoverScaleCompare
import SignedSite
import SignedWitness
import TraceSize
import SignedSize
import AppendixDifference
import CoverContract
import ZeroBathLabel
import CoverLabels
import ZeroBathPinch
import ZeroBathAncilla
import ZeroBathEntry
import ZeroBathComm
import ZeroBathProjection
import ZeroBathFlow
import ZeroBathDiamond
import ZeroBathLimit
import ZeroBath
import ZeroBathBoundGram
import ZeroBathBoundNorm
import ZeroBathBoundTrace
import ZeroBathBoundFinite
import CoverLoad
import CoverRoot
import CoverRootLine
import CoverRootBound
import ZeroBathWitness
import ZeroBathWitnessPair
import ZeroBathWitnessEval
import ZeroBathWitnessLower
import ZeroBathExact
import ZeroBathCapacity
import CoverInstance
import CoverApply
import AppendixA

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.traceBall
#print IsingStability.Stopped.traceSize
#print IsingStability.Stopped.diamondBall
#print IsingStability.Stopped.diamondSize
#print IsingStability.Stopped.bathAligned
#print IsingStability.Stopped.bathDifference
#print IsingStability.Stopped.bathSize
#print IsingStability.Stopped.zeroBathLabel
#print IsingStability.Stopped.zeroBathLimit
#print IsingStability.Stopped.zeroBathPinch
#print IsingStability.Stopped.zeroBathFlip
#print IsingStability.Stopped.zeroBathOdd
#print IsingStability.Stopped.zeroBathRemainder
#print IsingStability.Stopped.zeroBathState
#print IsingStability.Stopped.coverRoot
#print IsingStability.Stopped.coverTime
#print IsingStability.Stopped.coverBudget
#print IsingStability.Stopped.coverFactor
#print IsingStability.Stopped.coverCriterion
#print IsingStability.Stopped.coverFastCriterion
#print IsingStability.Stopped.coverOptTime
#print IsingStability.Stopped.coverOptCriterion
#print IsingStability.Stopped.LocalCover
#print IsingStability.Stopped.MRSCTInput
#print IsingStability.Stopped.CoverMixing
#print IsingStability.Stopped.ClockGrid.seedLaw
#print IsingStability.Stopped.ClockGrid.Schedule.cube
#print IsingStability.Stopped.ClockGrid.Schedule.mixed
#print IsingStability.Stopped.ClockGrid.Schedule.mixedRead
#check IsingStability.Stopped.bathOffset_loss
#check IsingStability.Stopped.bathSize_nonneg
#check IsingStability.Stopped.bathOffset_le
#check IsingStability.Stopped.bathAligned_field
#check IsingStability.Stopped.bathOffset_aligned
#check IsingStability.Stopped.ClockGrid.start_grid
#check IsingStability.Stopped.ClockGrid.Schedule.cut_step
#check IsingStability.Stopped.ClockGrid.Schedule.cut_eq
#check IsingStability.Stopped.ClockGrid.Schedule.probe_advance
#check IsingStability.Stopped.ClockGrid.Schedule.probe_between
#check IsingStability.Stopped.ClockGrid.seed_apply
#check IsingStability.Stopped.ClockGrid.seed_unit
#check IsingStability.Stopped.ClockGrid.Cover.volume_le
#check IsingStability.Stopped.ClockGrid.Null.volume_zero
#check IsingStability.Stopped.ClockGrid.seed_ae
#check IsingStability.Stopped.ClockGrid.Tower.draw_cell
#check IsingStability.Stopped.ClockGrid.Tower.fibre
#check IsingStability.Stopped.ClockGrid.Tower.observable
#check IsingStability.Stopped.ClockGrid.stable_events
#check IsingStability.Stopped.ClockGrid.Schedule.rational_grid
#check IsingStability.Stopped.ClockGrid.Schedule.rational_marginal
#check IsingStability.Stopped.ClockGrid.insert_rat
#check IsingStability.Stopped.ClockGrid.rational_cuts
#check IsingStability.Stopped.ClockGrid.real_cuts
#check IsingStability.Stopped.ClockGrid.approach_right
#check IsingStability.Stopped.ClockGrid.Schedule.read_invariant
#check IsingStability.Stopped.ClockGrid.Schedule.readings_match
#check IsingStability.Stopped.ClockGrid.Schedule.path_limit
#check IsingStability.Stopped.ClockGrid.Schedule.path_invariant
#check IsingStability.Stopped.ClockGrid.Schedule.path_measurable
#check IsingStability.Stopped.ClockGrid.bracket
#check IsingStability.Stopped.ClockGrid.Schedule.probe_match
#check IsingStability.Stopped.ClockGrid.Schedule.probe_null
#check IsingStability.Stopped.ClockGrid.Schedule.probe_ae
#check IsingStability.Stopped.ClockGrid.Schedule.seeded_distribution
#check IsingStability.Stopped.ClockGrid.Schedule.real_grid
#check IsingStability.Stopped.ClockGrid.Schedule.real_fdd
#check IsingStability.Stopped.ClockGrid.Schedule.le_wide
#check IsingStability.Stopped.ClockGrid.Schedule.wide_active
#check IsingStability.Stopped.ClockGrid.Schedule.whole_active
#check IsingStability.Stopped.ClockGrid.Schedule.cube_active
#check IsingStability.Stopped.ClockGrid.Schedule.cube_right
#check IsingStability.Stopped.ClockGrid.Schedule.cube_left
#check IsingStability.Stopped.ClockGrid.Schedule.cube_germ
#check IsingStability.Stopped.ClockGrid.Schedule.cube_restrict
#check IsingStability.Stopped.ClockGrid.Schedule.cube_ae
#check IsingStability.Stopped.ClockGrid.Schedule.cube_grid
#check IsingStability.Stopped.ClockGrid.Schedule.cube_fdd
#check IsingStability.Stopped.ClockGrid.Schedule.cube_map
#check IsingStability.Stopped.ClockGrid.Schedule.cube_marginal
#check IsingStability.Stopped.ClockGrid.Schedule.cube_follows
#check IsingStability.Stopped.ClockGrid.Schedule.cube_variation
#check IsingStability.Stopped.ClockGrid.Schedule.mixed_grid
#check IsingStability.Stopped.ClockGrid.Schedule.mixed_fdd
#check IsingStability.Stopped.coverTime_pos
#check IsingStability.Stopped.coverTime_decay
#check IsingStability.Stopped.coverTime_decay_lt
#check IsingStability.Stopped.coverFactor_pos
#check IsingStability.Stopped.coverFactor_eq
#check IsingStability.Stopped.coverBudget_nonneg
#check IsingStability.Stopped.coverCriterion_apply
#check IsingStability.Stopped.coverCriterion_expand
#check IsingStability.Stopped.cover_line_argument
#check IsingStability.Stopped.cover_tanh_lt
#check IsingStability.Stopped.coverLine_value
#check IsingStability.Stopped.coverCriterion_line
#check IsingStability.Stopped.coverLine_boundary
#check IsingStability.Stopped.coverLine_excluded
#check IsingStability.Stopped.coverLine_interval
#check IsingStability.Stopped.cover_budget_iff
#check IsingStability.Stopped.cover_window_iff
#check IsingStability.Stopped.cover_cap_mem
#check IsingStability.Stopped.coverCriterion_delta
#check IsingStability.Stopped.coverCriterion_window
#check IsingStability.Stopped.coverFastTime_pos
#check IsingStability.Stopped.coverFastTime_decay
#check IsingStability.Stopped.coverFastTime_iff
#check IsingStability.Stopped.coverFastFactor_pos
#check IsingStability.Stopped.coverFastFactor_eq
#check IsingStability.Stopped.coverFastCriterion_apply
#check IsingStability.Stopped.coverFastCriterion_expand
#check IsingStability.Stopped.coverFast_line_argument
#check IsingStability.Stopped.coverFastLine_value
#check IsingStability.Stopped.coverFastCriterion_line
#check IsingStability.Stopped.coverFastLine_boundary
#check IsingStability.Stopped.coverFastLine_excluded
#check IsingStability.Stopped.coverFastLine_interval
#check IsingStability.Stopped.coverFastTime_lt
#check IsingStability.Stopped.coverFastFactor_lt
#check IsingStability.Stopped.coverFast_cap_lt
#check IsingStability.Stopped.coverCriterion_improves
#check IsingStability.Stopped.coverFastCriterion_window
#check IsingStability.Stopped.coverFast_line_strict
#check IsingStability.Stopped.coverFast_line_witness
#check IsingStability.Stopped.signedSite_sub
#check IsingStability.Stopped.signedSite_amp
#check IsingStability.Stopped.signedSite_op
#check IsingStability.Stopped.signedSite_trace
#check IsingStability.Stopped.signedSite_complete
#check IsingStability.Stopped.pointInput_state
#check IsingStability.Stopped.pointInput_norm
#check IsingStability.Stopped.signedSite_pauliZ
#check IsingStability.Stopped.signedSite_point
#check IsingStability.Stopped.signedSite_test
#check IsingStability.Stopped.signedSite_attains
#check IsingStability.Stopped.traceBall_zero
#check IsingStability.Stopped.traceSize_nonneg
#check IsingStability.Stopped.traceSize_le
#check IsingStability.Stopped.traceSize_gkls
#check IsingStability.Stopped.diamondSize_le
#check IsingStability.Stopped.signedSite_norm
#check IsingStability.Stopped.signedSite_dual_size
#check IsingStability.Stopped.bathDifference_signed
#check IsingStability.Stopped.bathDifference_point
#check IsingStability.Stopped.bathDifference_max
#check IsingStability.Stopped.bathDifference_dual
#check IsingStability.Stopped.bathDifference_attained
#check IsingStability.Stopped.appendix_A1
#check IsingStability.Stopped.MRSCTInput.strict
#check IsingStability.Stopped.zeroBathLabel_iff
#check IsingStability.Stopped.zeroBath_field_diff
#check IsingStability.Stopped.zeroBath_flip_label
#check IsingStability.Stopped.zeroBath_own_label
#check IsingStability.Stopped.coverLabelKey_inj
#check IsingStability.Stopped.coverLabel_realise
#check IsingStability.Stopped.coverLabel_range
#check IsingStability.Stopped.coverLabel_reps
#check IsingStability.Stopped.coverLabel_card
#check IsingStability.Stopped.zeroBathPinch_apply
#check IsingStability.Stopped.zeroBathPinch_idem
#check IsingStability.Stopped.zeroBathPinch_X
#check IsingStability.Stopped.zeroBathFlip_apply
#check IsingStability.Stopped.zeroBathPinch_Z
#check IsingStability.Stopped.zeroBathFlip_pinched
#check IsingStability.Stopped.zeroBathFlip_sq
#check IsingStability.Stopped.zeroBath_label_trace
#check IsingStability.Stopped.zeroBath_amp_pinched
#check IsingStability.Stopped.zeroBath_amp_flipped
#check IsingStability.Stopped.zeroBath_rate
#check IsingStability.Stopped.zeroBath_gen
#check IsingStability.Stopped.zeroBath_self_dual
#check IsingStability.Stopped.zeroBath_flow_dual
#check IsingStability.Stopped.zeroBath_unit
#check IsingStability.Stopped.zeroBathFlip_comp
#check IsingStability.Stopped.zeroBathFlip_comm
#check IsingStability.Stopped.zeroBath_comm
#check IsingStability.Stopped.zeroBath_observable_comm
#check IsingStability.Stopped.zeroBathLimit_apply
#check IsingStability.Stopped.zeroBathOdd_apply
#check IsingStability.Stopped.zeroBathLimit_flip
#check IsingStability.Stopped.zeroBathLimit_iff
#check IsingStability.Stopped.zeroBathLimit_idem
#check IsingStability.Stopped.zeroBath_trivial
#check IsingStability.Stopped.zeroBath_bulk
#check IsingStability.Stopped.zeroBath_bulk_sectors
#check IsingStability.Stopped.zeroBath_split
#check IsingStability.Stopped.zeroBath_eigen
#check IsingStability.Stopped.zeroBath_flow
#check IsingStability.Stopped.zeroBath_flow_error
#check IsingStability.Stopped.zeroBath_convex
#check IsingStability.Stopped.zeroBath_amp_error
#check IsingStability.Stopped.zeroBath_diamond
#check IsingStability.Stopped.zeroBath_tendsto
#check IsingStability.Stopped.zeroBath_dual_tendsto
#check IsingStability.Stopped.zeroBath_fixed
#check IsingStability.Stopped.zeroBath_factor
#check IsingStability.Stopped.zeroBath_paper_budget
#check IsingStability.Stopped.zeroBath_shorter
#check IsingStability.Stopped.zeroBath_paper
#check IsingStability.Stopped.zeroBath_local
#check IsingStability.Stopped.zeroBath_at_five
#check IsingStability.Stopped.zeroBathGram
#check IsingStability.Stopped.zeroBathRemainder_apply
#check IsingStability.Stopped.zeroBathRemainder_gram
#check IsingStability.Stopped.zeroBathRemainder_psd
#check IsingStability.Stopped.zeroBathWeight_symm
#check IsingStability.Stopped.zeroBathRemainder_lift
#check IsingStability.Stopped.zeroBathRemainder_hermitian
#check IsingStability.Stopped.zeroBathRemainder_trace
#check IsingStability.Stopped.zeroBathRemainder_pair
#check IsingStability.Stopped.zeroBathRemainder_norm
#check IsingStability.Stopped.zeroBath_recip
#check IsingStability.Stopped.zeroBathRemainder_trace_bound
#check IsingStability.Stopped.zeroBath_finite_estimate
#check IsingStability.Stopped.zeroBathLabels_mem
#check IsingStability.Stopped.zeroBathLabels_pos
#check IsingStability.Stopped.zeroBath_amp_remainder
#check IsingStability.Stopped.zeroBath_finite
#check IsingStability.Stopped.traceSize_scaled
#check IsingStability.Stopped.cover_extra
#check IsingStability.Stopped.cover_incidence
#check IsingStability.Stopped.cover_strength
#check IsingStability.Stopped.cover_change
#check IsingStability.Stopped.cover_total_change
#check IsingStability.Stopped.coverRoot_split
#check IsingStability.Stopped.coverRoot_bounds
#check IsingStability.Stopped.coverRoot_iff
#check IsingStability.Stopped.coverRoot_dim
#check IsingStability.Stopped.coverOptTime_pos
#check IsingStability.Stopped.coverOptTime_lt
#check IsingStability.Stopped.coverOptTime_iff
#check IsingStability.Stopped.coverRoot_six
#check IsingStability.Stopped.coverOptTime_line
#check IsingStability.Stopped.coverOpt_line_argument
#check IsingStability.Stopped.coverOptLine_value
#check IsingStability.Stopped.coverOptCriterion_line
#check IsingStability.Stopped.coverOptCriterion_line_explicit
#check IsingStability.Stopped.coverOpt_line_strict
#check IsingStability.Stopped.coverOpt_line_witness
#check IsingStability.Stopped.coverOptTime_eq
#check IsingStability.Stopped.coverOptCriterion_of_fast
#check IsingStability.Stopped.coverOptTime_uniform
#check IsingStability.Stopped.zeroBathVec_norm
#check IsingStability.Stopped.zeroBathVec_trace
#check IsingStability.Stopped.zeroBathState_state
#check IsingStability.Stopped.zeroBathState_sq
#check IsingStability.Stopped.zeroBathState_apply
#check IsingStability.Stopped.zeroBathState_pair
#check IsingStability.Stopped.zeroBathState_reflection
#check IsingStability.Stopped.zeroBathState_lower
#check IsingStability.Stopped.zeroBath_transfer_trace
#check IsingStability.Stopped.zeroBath_flip_expect
#check IsingStability.Stopped.zeroBath_pinch_expect
#check IsingStability.Stopped.zeroBath_error_trace
#check IsingStability.Stopped.zeroBath_error_expect
#check IsingStability.Stopped.zeroBath_witness_lower
#check IsingStability.Stopped.zeroBath_choose
#check IsingStability.Stopped.zeroBath_attains
#check IsingStability.Stopped.zeroBath_diamond_max
#check IsingStability.Stopped.zeroBath_diamond_exact
#check IsingStability.Stopped.zeroBath_capacity
#check IsingStability.Stopped.zeroBath_diamond_torus
#check IsingStability.Stopped.zeroBath_uniform_slack
#check IsingStability.Stopped.cover_site_bound
#check IsingStability.Stopped.cover_fintype
#check IsingStability.Stopped.cover_instance
#check IsingStability.Stopped.cover_apply
#check IsingStability.Stopped.zeroBath_half_iff
#check IsingStability.Stopped.zeroBath_least_time
#check IsingStability.Stopped.appendix_opt
#check IsingStability.Stopped.appendix_fast
#check IsingStability.Stopped.appendix_A2

section
open scoped Matrix.Norms.L2Operator
variable {d L : ℕ} (k : ℕ) (J h β ε ν κ : ℝ) (i : TorusSite d L) (hl : 3 ≤ L)
    (hJ : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν) (ext : MRSCTInput)

example : bathDifference J h β i κ = torusSiteGen J h β 0 i - torusSiteGen J h 0 0 i :=
  (bathDifference_signed J h β i κ).trans (bathDifference_signed J h β i 0).symm

example (x : Spin (TorusSite d L)) : bathDifference J h β i κ (pointInput x) =
    bathOffset β (torusLoss J h i x) • (pointInput (fullFlip i x) - pointInput x) :=
  bathDifference_point J h β i κ x

example : IsGreatest (traceBall (bathDifference J h β i κ)) (bathSize d J h β) :=
  (bathDifference_max J h β i hl hJ.le hb κ).1

example : IsGreatest (diamondBall (bathDifference J h β i κ)) (bathSize d J h β) :=
  (bathDifference_max J h β i hl hJ.le hb κ).2

example : traceSize (bathDifference J h β i κ) = Real.tanh (β * (2*(d:ℝ)*J + |h|)) :=
  (appendix_A1 J h β i hl hJ.le hb κ).1

example : diamondSize (bathDifference J h β i κ) = Real.tanh (β * (2*(d:ℝ)*J + |h|)) :=
  (appendix_A1 J h β i hl hJ.le hb κ).2.1

example : inducedNorm (observableDual (bathDifference J h β i κ)) = bathSize d J h β :=
  bathDifference_dual J h β i hl hJ.le hb κ

example : traceNorm (bathDifference J h β i κ (pointInput (bathAligned h))) = bathSize d J h β :=
  (bathDifference_attained J h β i hl hJ.le hb κ).2.2

example : (Finset.univ.filter fun j => i ∈ closedNbr j).card = 2*d+1 :=
  cover_incidence hl i

example : (∑ j, if i ∈ closedNbr j then traceSize (torusSiteGen J h β 0 j) else 0)
    ≤ (↑(2*d+1) : ℝ)*2 := cover_strength J h β hl i

example : (∑ j, if i ∈ closedNbr j then traceSize (bathDifference J h β j 0) else 0) =
    (↑(2*d+1) : ℝ)*Real.tanh (β * (2*(d:ℝ)*J + |h|)) := cover_change J h β hl hJ.le hb i

example (t : ℝ) (ht : 0 ≤ t) :
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) ≤ 1/2 ↔
    coverOptTime d ≤ t := zeroBath_half_iff J h i hl hJ t ht

example : IsLeast {t : ℝ | 0 ≤ t ∧
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) ≤ 1/2}
    (coverOptTime d) := zeroBath_least_time J h i hl hJ

example (hc : coverOptCriterion d k J h β ε ν) : CoverMixing d k J h β ε ν :=
  appendix_opt J h hJ ext d k β ε ν hb he hn hc

example (hc : coverFastCriterion d k J h β ε ν) : CoverMixing d k J h β ε ν :=
  appendix_fast J h hJ ext d k β ε ν hb he hn hc

example (hc : coverCriterion d k J h β ε ν) : CoverMixing d k J h β ε ν :=
  appendix_A2 J h hJ ext d k β ε ν hb he hn hc
end


section
variable (d k : ℕ) (J h β ε ν s : ℝ) (hk : k ≤ 3)

example : 0 < coverTime := coverTime_pos
example : Real.exp (-coverTime)+2*Real.exp (-coverTime/2) = 11/25 := coverTime_decay

example : coverFactor d k = 4*coverTime*(↑(2*d+1) : ℝ)^2*↑(max (2*d+1) k) :=
  coverFactor_eq d k

example (hs : s ≤ coverBudget d J h β ε ν) (hc : coverCriterion d k J h β ε ν) :
    4*coverTime * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) * s < 1/2 :=
  coverCriterion_apply d k J h β ε ν s hs hc

example (hn : 0 < ν) : coverCriterion d k J h β ε ν ↔
    ε < ((2*coverFactor d k)⁻¹ - (↑(2*d+1) : ℝ) * Real.tanh (β*(2*(d:ℝ)*J + |h|))) / ν :=
  coverCriterion_delta d k J h β ε ν hn

example (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε*ν) :
    let C := (2*coverFactor d k)⁻¹
    coverCriterion d k J h β ε ν ↔ ε*ν < C ∧
      β ∈ Set.Ico 0 (Real.artanh ((C - ε*ν)/(↑(2*d+1) : ℝ)) / (2*(d:ℝ)*J+|h|)) :=
  coverCriterion_window d k J h β ε ν hd hJ hb he

example : 2*Real.exp (-coverFastTime/2) = 1/2 := coverFastTime_decay
example (t : ℝ) : 2*Real.exp (-t/2) ≤ 1/2 ↔ coverFastTime ≤ t := coverFastTime_iff t
example : coverFastFactor d k < coverFactor d k := coverFastFactor_lt d k

example (hs : s ≤ coverBudget d J h β ε ν) (hc : coverFastCriterion d k J h β ε ν) :
    4*coverFastTime * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) * s < 1/2 :=
  coverFastCriterion_apply d k J h β ε ν s hs hc

example (hc : coverCriterion d k J h β ε ν) : coverFastCriterion d k J h β ε ν :=
  coverCriterion_improves d k J h β ε ν hc

example (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε*ν) :
    let C := (2*coverFastFactor d k)⁻¹
    coverFastCriterion d k J h β ε ν ↔ ε*ν < C ∧
      β ∈ Set.Ico 0 (Real.artanh ((C - ε*ν)/(↑(2*d+1) : ℝ)) / (2*(d:ℝ)*J+|h|)) :=
  coverFastCriterion_window d k J h β ε ν hd hJ hb he

include hk
example : coverCriterion 1 k J h β 0 ν ↔ β*(2*J+|h|) < Real.artanh ((1296*Real.log 5)⁻¹) :=
  coverCriterion_line k hk J h β ν

example : coverFastCriterion 1 k J h β 0 ν ↔ β*(2*J+|h|) < Real.artanh ((1296*Real.log 4)⁻¹) :=
  coverFastCriterion_line k hk J h β ν

example (he : β*(2*J+|h|) = Real.artanh ((1296*Real.log 5)⁻¹)) :
    coverFactor 1 k * coverBudget 1 J h β 0 ν = 1/2 := coverLine_boundary k hk J h β ν he

example (he : β*(2*J+|h|) = Real.artanh ((1296*Real.log 4)⁻¹)) :
    coverFastFactor 1 k * coverBudget 1 J h β 0 ν = 1/2 := coverFastLine_boundary k hk J h β ν he

example (he : Real.artanh ((1296*Real.log 4)⁻¹) ≤ β*(2*J+|h|)) :
    ¬coverFastCriterion 1 k J h β 0 ν := coverFastLine_excluded k hk J h β ν he

example (hJ : 0 < J) :
    ∃ β : ℝ, 0 < β ∧ coverFastCriterion 1 k J h β 0 ν ∧ ¬coverCriterion 1 k J h β 0 ν :=
  coverFast_line_witness k hk J h ν hJ
end

section
variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L) (hL : 3 ≤ L) (hJ : 0 < J)
include hL hJ
example : ∃ reps : Bool × Fin (2*d+1) → Spin (TorusSite d L),
    Function.Injective (zeroBathLabel J h i ∘ reps) := coverLabel_reps J h i hL hJ

example : (Finset.univ.image (zeroBathLabel J h i)).card = 2*(2*d+1) :=
  coverLabel_card J h i hL hJ
end

section
variable (d k : ℕ) (J h β ε ν t : ℝ)
example : coverRoot 6 = (5 + 2 * Real.sqrt 7)/3 := coverRoot_six
example : 0 < coverOptTime d := coverOptTime_pos d
example : coverOptTime d < coverFastTime := coverOptTime_lt d

example : (let x := Real.exp (-t/2); 2*x-(2*x-x^2)/(↑(2*(2*d+1)):ℝ)) ≤ 1/2 ↔
    coverOptTime d ≤ t := coverOptTime_iff d t

example : let x := Real.exp (-coverOptTime d/2)
          2*x-(2*x-x^2)/(↑(2*(2*d+1)):ℝ) = 1/2 := coverOptTime_eq d

example : (∀ j : ℕ, 1 ≤ j → coverOptTime j ≤ t) ↔ coverFastTime ≤ t :=
  coverOptTime_uniform t

example (hf : coverFastCriterion d k J h β ε ν) : coverOptCriterion d k J h β ε ν :=
  coverOptCriterion_of_fast d k J h β ε ν hf

example (hk : k ≤ 3) : coverOptCriterion 1 k J h β 0 ν ↔
    β*(2*J+|h|) < Real.artanh ((1296*Real.log ((5+2*Real.sqrt 7)/3))⁻¹) :=
  coverOptCriterion_line_explicit k hk J h β ν

example (hk : k ≤ 3) (hJ : 0 < J) :
    ∃ β : ℝ, 0 < β ∧ coverOptCriterion 1 k J h β 0 ν ∧ ¬coverFastCriterion 1 k J h β 0 ν :=
  coverOpt_line_witness k hk J h ν hJ
end


section
open ClockGrid ClockPast MeasureTheory
open scoped ENNReal
variable {d R U n : ℕ} {J h β : ℝ} (S T : Schedule d J h β)
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Span) (t : Seed)
    {I Y : Type} [Fintype I] (r : I → ℕ) (u : I → Span) (l : List Span)
    (hl : valid l) (hu : ∀ i, seen (u i) l)

example : seedLaw = Measure.comap Subtype.val (volume : Measure ℝ) := rfl
example : seedLaw Set.univ = 1 := seed_unit
example : IsProbabilityMeasure seedLaw := inferInstance

example {E : Seed → Prop} (he : ClockGrid.Null E) : seedLaw {z | E z} = 0 :=
  he.volume_zero

example (z : S.tower.A n) : seedLaw {s | S.tower.draw n s = z} = ENNReal.ofReal (S.tower.wt n z) :=
  (S.tower.draw_cell n z).2

example : ∃ v, x.val < v ∧ ∀ y : Span, x.val ≤ y.val → y.val < v → S.cube R t y = S.cube R t x :=
  S.cube_right R t x

example (hx : 0 < x.val) : ∃ (z : Shot d J h β R) (v : ℝ), 0 ≤ v ∧ v < x.val ∧
    ∀ y : Span, v < y.val → y.val < x.val → S.cube R t y = z := S.cube_left R t x hx

example (hr : R ≤ U) : S.cube R t x = clipAtom _ (clockInclude d hr) (S.cube U t x) :=
  S.cube_restrict hr t x

example (y : Span) (hxy : x.val ≤ y.val) : Follows (S.cube R t x) (S.cube R t y) :=
  S.cube_follows R t hxy

example (v : ℕ → Span) (hv : ∀ i, i < n → (v i).val ≤ (v (i+1)).val)
    (hm : ∀ i, i < n → S.cube R t (v i) ≠ S.cube R t (v (i+1)))
    (hx : (v n).val ≤ x.val) : n ≤ (S.cube (Schedule.wide d R) t x).1.1 :=
  S.cube_variation R t x v hv hm hx

include hd

example : ∀ᵐ z ∂seedLaw, ∀ m q, S.cube m z (asSpan q) = S.sample m q z :=
  S.cube_ae hd

example (g : (I → Schedule.Local d J h β R) → Y) (y : Y) :
    seedLaw (S.pathEvent R u g y) = seedLaw (T.pathEvent R u g y) :=
  S.path_invariant T hd R u g y

include hl hu in
example (g : (I → Shot d J h β R) → Y) (y : Y) :
    seedLaw {s | g (fun i => S.cube R s (u i)) = y} =
      ENNReal.ofReal (pushMass (g ∘ Schedule.snapshots u l) ((past d J h β l).mass R) y) :=
  (S.cube_grid hd R u l hl hu g y).2

include hl hu in
example [MeasurableSpace Y] (g : (I → Shot d J h β R) → Y) (A : Set Y) (hA : MeasurableSet A) :
    (seedLaw.map (fun s => g fun i => S.cube R s (u i))) A =
      ENNReal.ofReal (pushMass (fun z => g (Schedule.snapshots u l z) ∈ A)
        ((past d J h β l).mass R) True) := (S.cube_map hd R u l hl hu g).2 A hA

include hl hu in
example (hr : ∀ i, r i ≤ U) (g : (∀ i, Shot d J h β (r i)) → Y) (y : Y) :
    MeasurableSet {s | g (S.mixed r u s) = y} ∧ seedLaw {s | g (S.mixed r u s) = y} =
      ENNReal.ofReal (pushMass (g ∘ Schedule.mixedRead r u l hr) ((past d J h β l).mass U) y) :=
  S.mixed_grid hd r u l hl hu hr g y

include hJ hb in
example : ∃ Q, CompatibleCubes d J h β x.val (uInfinity d J h β x.val) Q ∧
      ∀ m z, MeasurableSet {s | S.cube m s x = z} ∧
        seedLaw {s | S.cube m s x = z} = ENNReal.ofReal (clockJointMass _ (Q m) z) :=
  S.cube_marginal hd hJ hb x

include hJ hb in
example (q : Time) : ∃ Q, CompatibleCubes d J h β (stamp q) (uInfinity d J h β (stamp q)) Q ∧
      ∀ m z, MeasurableSet {s | S.sample m q s = z} ∧
        seedLaw {s | S.sample m q s = z} = ENNReal.ofReal (clockJointMass _ (Q m) z) :=
  S.rational_marginal hd hJ hb q

end


section
open scoped Matrix.Norms.L2Operator
open Filter Topology
variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L) (σ τ : Spin (TorusSite d L))
    (O : Block (Spin (TorusSite d L))) (t : ℝ) (ht : 0 ≤ t)
    (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × Spin (TorusSite d L)))

example (hk : σ k = τ k) :
    zeroBathLabel J h i (fullFlip k σ) = zeroBathLabel J h i (fullFlip k τ) ↔
      zeroBathLabel J h i σ = zeroBathLabel J h i τ :=
  zeroBath_flip_label J h i k σ τ hk

example : torusSiteGen J h 0 0 i (Matrix.single σ τ 1) =
    (1/2:ℝ) • ((if zeroBathLabel J h i σ = zeroBathLabel J h i τ then
      Matrix.single (fullFlip i σ) (fullFlip i τ) 1 else 0) - Matrix.single σ τ 1) :=
  zeroBath_unit J h i σ τ

example : Commute (torusSiteGen J h 0 0 i) (torusSiteGen J h 0 0 k) :=
  zeroBath_comm J h i k

example : Commute (observableDual (torusSiteGen J h 0 0 i))
    (observableDual (torusSiteGen J h 0 0 k)) := zeroBath_observable_comm J h i k

example : zeroBathPinch J h i (spinAd i false O) =
    spinAd i false (zeroBathPinch J h i O) := zeroBathPinch_X J h i O

example : EntryFlow.flow (torusSiteGen J h 0 0 i) t O =
    zeroBathLimit J h i O + Real.exp (-t) • zeroBathOdd J h i O +
      Real.exp (-t/2) • (O - zeroBathPinch J h i O) :=
  zeroBath_flow J h i t O

example : Tendsto (fun t => EntryFlow.flow (torusSiteGen J h 0 0 i) t O)
    atTop (𝓝 (zeroBathLimit J h i O)) := zeroBath_tendsto J h i O

example : Tendsto (fun t => flowDual (torusSiteGen J h 0 0 i) t O)
    atTop (𝓝 (zeroBathLimit J h i O)) := zeroBath_dual_tendsto J h i O

example (z : Bool) : spinAd i z (zeroBathLimit J h i O) = zeroBathLimit J h i O :=
  zeroBath_trivial J h i O z

example (hx : observableDual (torusSiteGen J h 0 0 i) O = 0) (z : Bool) : spinAd i z O = O :=
  zeroBath_bulk J h i O hx z

example : Real.exp (-(2 * Real.log 5)) + 2 * Real.exp (-(2 * Real.log 5)/2) = (11/25:ℝ) :=
  zeroBath_paper_budget

example : traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) (2 * Real.log 4) X -
    zeroBathLimit J h i X) M) ≤ (1/2:ℝ) * traceNorm M := zeroBath_local J h i A M

example : traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) (2 * Real.log 5) X -
    zeroBathLimit J h i X) M) ≤ (2/5:ℝ) * traceNorm M := zeroBath_at_five J h i A M

example : let m := (zeroBathLabels J h i).card
    traceNorm (amp A (zeroBathPinch J h i) M - (m:ℝ)⁻¹ • M) ≤
      (1-(m:ℝ)⁻¹) * traceNorm M := zeroBath_amp_remainder J h i A M

include ht

example : traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
    zeroBathLimit J h i X) M) ≤ 2 * Real.exp (-t/2) * traceNorm M :=
  zeroBath_diamond J h i t ht A M

example : let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    ∃ ρ : Block (↥(zeroBathLabels J h i) × Spin (TorusSite d L)),
      IsState ρ ∧ ρ * ρ = ρ ∧
      traceNorm (amp _ (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) ρ) =
        2*a-(2*a-a^2)/m := zeroBath_attains J h i t ht

example : let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    IsGreatest (diamondBall (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i))
      (2*a-(2*a-a^2)/m) := zeroBath_diamond_max J h i t ht

example : let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) =
      2*a-(2*a-a^2)/m := zeroBath_diamond_exact J h i t ht

example (hL : 3 ≤ L) (hJ : 0 < J) : let a := Real.exp (-t/2)
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) =
      2*a-(2*a-a^2)/(↑(2*(2*d+1)):ℝ) := zeroBath_diamond_torus J h i hL hJ t ht

omit ht in
example (hL : 3 ≤ L) (hJ : 0 < J) :
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) (2*Real.log 4) - zeroBathLimit J h i) <
      1/2 := (zeroBath_uniform_slack J h i hL hJ).2
end


