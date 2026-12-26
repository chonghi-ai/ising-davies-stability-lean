import ClockConcatWord
import ClockConcatMass
import ClockConcatMiddle
import ClockConcatPair
import ClockConcatWindow
import ClockConcatLimit
import ClockConcatCubes
import CoherentUnit
import FiberNorm
import FieldBallMetric
import FieldBallFace
import FieldBallLine
import FieldBall
import MaskDamping
import RegionBasis
import CoherentGibbs
import CoherentSectors
import CoherentBoundary
import FrozenLimit
import RegionMask
import MaskNorm
import MaskComm
import CoherentCriterion
import CoherentBall
import MaskActive
import MaskBounds
import MaskTelescope
import RegionFlow
import RegionChannel
import RegionFiber
import RegionDistance
import RegionConvergence
import RegionKraus
import RegionKrausCP
import RegionResults
import RegionFormula
import RegionEmpty
import RegionKrausCases
import RegionSharp
import RegionSupport

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.jumpOn
#print IsingStability.Stopped.frequencyJump
#print IsingStability.Stopped.regionSubsystem
#print IsingStability.Stopped.regionJoin
#print IsingStability.Stopped.regionInside
#print IsingStability.Stopped.regionExtend
#print IsingStability.Stopped.regionField
#print IsingStability.Stopped.regionXi
#print IsingStability.Stopped.sectorTest
#print IsingStability.Stopped.fieldLabel
#print IsingStability.Stopped.RegionMixing
#print IsingStability.Stopped.NormalizedRegionKraus
#print IsingStability.Stopped.coherentBoundary
#print IsingStability.Stopped.frozenWorst
#print IsingStability.Stopped.clockConcat
#print IsingStability.Stopped.clockContinue
#print IsingStability.Stopped.ClockPairLaw
#print IsingStability.Stopped.CompatiblePairs
#check IsingStability.Stopped.clockConcat_empty
#check IsingStability.Stopped.clockConcat_append
#check IsingStability.Stopped.clockConcat_assoc
#check IsingStability.Stopped.clockClip_concat
#check IsingStability.Stopped.cellProduct_concat
#check IsingStability.Stopped.clockSliceAt_concat
#check IsingStability.Stopped.clockConcat_cancel
#check IsingStability.Stopped.orderedClock_convolution
#check IsingStability.Stopped.clockRecordWeight_nonneg
#check IsingStability.Stopped.clockRecordWeight_one
#check IsingStability.Stopped.clockCut_convolution
#check IsingStability.Stopped.clockConcat_push
#check IsingStability.Stopped.clockRecordWeight_clip
#check IsingStability.Stopped.clockFollow_append
#check IsingStability.Stopped.clockFollow_run
#check IsingStability.Stopped.clockFollow_middle
#check IsingStability.Stopped.clockContinue_join
#check IsingStability.Stopped.clockContinue_append
#check IsingStability.Stopped.clockContinue_free
#check IsingStability.Stopped.clockContinue_clip
#check IsingStability.Stopped.pushMass_one
#check IsingStability.Stopped.pushMass_prod
#check IsingStability.Stopped.pushMass_first
#check IsingStability.Stopped.clockMerged_clip
#check IsingStability.Stopped.clipClockPair_trans
#check IsingStability.Stopped.clockRecord_marginal
#check IsingStability.Stopped.clockPairClip_trans
#check IsingStability.Stopped.clockMergedLaw_clip
#check IsingStability.Stopped.clockPairFrom_law
#check IsingStability.Stopped.pushMass_lower
#check IsingStability.Stopped.ClockPairLaw.first
#check IsingStability.Stopped.ClockPairLaw.merged
#check IsingStability.Stopped.ClockPairLaw.clip
#check IsingStability.Stopped.clockPairBound_summable
#check IsingStability.Stopped.ClockPairLaw.le
#check IsingStability.Stopped.clockPair_push_limit
#check IsingStability.Stopped.clockPairLaw_limit
#check IsingStability.Stopped.cubePair_subsequence
#check IsingStability.Stopped.CompatibleCubes.extend_pair
#check IsingStability.Stopped.CompatiblePairs.merged
#check IsingStability.Stopped.compatible_pair_join
#check IsingStability.Stopped.uInfinity_two_times
#check IsingStability.Stopped.matched_site_unit
#check IsingStability.Stopped.paired_unit_right
#check IsingStability.Stopped.paired_unit_left
#check IsingStability.Stopped.paired_unit_pinch
#check IsingStability.Stopped.pairedEnsemble_state
#check IsingStability.Stopped.pairedEnsemble_pinch
#check IsingStability.Stopped.pairedEnsemble_self_pinch
#check IsingStability.Stopped.pairedEnsemble_trace
#check IsingStability.Stopped.fiber_norm_le
#check IsingStability.Stopped.signedCoord_ball_move
#check IsingStability.Stopped.torusDepth_up
#check IsingStability.Stopped.fieldBall_active
#check IsingStability.Stopped.fieldBall_boundary
#check IsingStability.Stopped.activeSites_geoBall
#check IsingStability.Stopped.fieldFaceLevel_le
#check IsingStability.Stopped.fieldFaceLevel_step
#check IsingStability.Stopped.fieldBall_step_mem
#check IsingStability.Stopped.fieldFace_reached
#check IsingStability.Stopped.fieldFace_neighbors
#check IsingStability.Stopped.fieldLine_neighbors
#check IsingStability.Stopped.fieldLine_injective
#check IsingStability.Stopped.fieldLine_radius_one
#check IsingStability.Stopped.fieldStripe_alternates
#check IsingStability.Stopped.fieldStripe_same
#check IsingStability.Stopped.fieldStripe_witness
#check IsingStability.Stopped.fieldBall_collision_iff
#check IsingStability.Stopped.mask_damped_decay
#check IsingStability.Stopped.regionJoin_active
#check IsingStability.Stopped.regionJoin_boundary
#check IsingStability.Stopped.regionJoin_injective
#check IsingStability.Stopped.regionJoin_flip
#check IsingStability.Stopped.regionLoss_join
#check IsingStability.Stopped.pairedGibbs_sum
#check IsingStability.Stopped.regionLoss_of_field
#check IsingStability.Stopped.active_paired_unit
#check IsingStability.Stopped.subsystem_paired_unit
#check IsingStability.Stopped.pairedGibbs_stationary
#check IsingStability.Stopped.pairedGibbs_flow
#check IsingStability.Stopped.paired_pinch
#check IsingStability.Stopped.paired_diagonal_state
#check IsingStability.Stopped.paired_off_trace
#check IsingStability.Stopped.paired_diagonal_right
#check IsingStability.Stopped.paired_diagonal_left
#check IsingStability.Stopped.paired_signs
#check IsingStability.Stopped.paired_expansion
#check IsingStability.Stopped.boundaryExchange_inv
#check IsingStability.Stopped.boundarySwap_join
#check IsingStability.Stopped.boundaryPair_ne
#check IsingStability.Stopped.coherentBoundary_sum
#check IsingStability.Stopped.coherentBoundary_pinch
#check IsingStability.Stopped.coherentBoundary_norm
#check IsingStability.Stopped.coherentBoundary_components
#check IsingStability.Stopped.coherentBoundary_stationary
#check IsingStability.Stopped.coherentBoundary_exact
#check IsingStability.Stopped.frozenKernel_pos
#check IsingStability.Stopped.frozen_minorization
#check IsingStability.Stopped.frozenKernel_limit
#check IsingStability.Stopped.frozenTV_limit
#check IsingStability.Stopped.frozenWorst_nonneg
#check IsingStability.Stopped.frozenWorst_limit
#check IsingStability.Stopped.pairMask_apply
#check IsingStability.Stopped.regionExtend_mem
#check IsingStability.Stopped.regionJoin_self
#check IsingStability.Stopped.regionInside_join
#check IsingStability.Stopped.maskLabel_norm
#check IsingStability.Stopped.spinMask_norm
#check IsingStability.Stopped.fieldMask_norm
#check IsingStability.Stopped.regionLoss_ne_field
#check IsingStability.Stopped.mask_Z_entry
#check IsingStability.Stopped.mask_active_entry
#check IsingStability.Stopped.mask_region_comm
#check IsingStability.Stopped.coherentBoundary_mismatch
#check IsingStability.Stopped.coherentBoundary_stationary_iff
#check IsingStability.Stopped.coherentBoundary_ball_iff
#check IsingStability.Stopped.masked_gain_zero
#check IsingStability.Stopped.mask_active_decay
#check IsingStability.Stopped.spinMask_stable
#check IsingStability.Stopped.spinMask_decay
#check IsingStability.Stopped.activeMask_decay
#check IsingStability.Stopped.regionField_active_flip
#check IsingStability.Stopped.fieldMask_stable
#check IsingStability.Stopped.fieldMask_decay
#check IsingStability.Stopped.mask_coord_telescope
#check IsingStability.Stopped.region_spin_telescope
#check IsingStability.Stopped.region_field_telescope
#check IsingStability.Stopped.regionDual_paired
#check IsingStability.Stopped.regionFlow_paired
#check IsingStability.Stopped.regionField_join
#check IsingStability.Stopped.sectorTest_apply
#check IsingStability.Stopped.regionXi_trace
#check IsingStability.Stopped.regionXi_unit
#check IsingStability.Stopped.regionFlow_match
#check IsingStability.Stopped.regionToggle_twice
#check IsingStability.Stopped.regionShift_write
#check IsingStability.Stopped.regionFiber_bound
#check IsingStability.Stopped.block_limit_of_traceNorm
#check IsingStability.Stopped.regionDistance_lower
#check IsingStability.Stopped.regionMixing_of_mask
#check IsingStability.Stopped.regionKraus_entry
#check IsingStability.Stopped.sectorTest_kraus
#check IsingStability.Stopped.regionXi_kraus
#check IsingStability.Stopped.regionKraus_unital
#check IsingStability.Stopped.regionKraus_complete
#check IsingStability.Stopped.regionKraus_preserves_trace
#check IsingStability.Stopped.regionXi_amp_psd
#check IsingStability.Stopped.regionXi_amp_trace
#check IsingStability.Stopped.regionXi_cptp
#check IsingStability.Stopped.fieldLabel_match
#check IsingStability.Stopped.spinLabel_match
#check IsingStability.Stopped.proposition_71
#check IsingStability.Stopped.proposition_71_v2
#check IsingStability.Stopped.proposition_72
#check IsingStability.Stopped.regionXi_expand
#check IsingStability.Stopped.regionXi_spin_formula
#check IsingStability.Stopped.regionWrite_join
#check IsingStability.Stopped.regionXi_field_formula
#check IsingStability.Stopped.inside_unique
#check IsingStability.Stopped.empty_frozenWorst
#check IsingStability.Stopped.empty_regionSubsystem
#check IsingStability.Stopped.empty_sectorTest
#check IsingStability.Stopped.empty_regionXi
#check IsingStability.Stopped.normalized_region_kraus
#check IsingStability.Stopped.spinLabel_kraus
#check IsingStability.Stopped.fieldLabel_kraus
#check IsingStability.Stopped.region_eigen_flow
#check IsingStability.Stopped.singleton_inactive
#check IsingStability.Stopped.singleton_generator
#check IsingStability.Stopped.singleton_distance
#check IsingStability.Stopped.frequencyJump_apply
#check IsingStability.Stopped.neighbour_changes_loss
#check IsingStability.Stopped.frequencyJump_support
#check IsingStability.Stopped.dephasingJump_support

section
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
   (hl : 3 ≤ L) (hd : 0 < d) (hk : 0 < κ) (hj : 0 < J) (hb : 0 ≤ β)
   (M : Block (Spin ↥A)) (t : ℝ) (ht : 0 ≤ t)

example : Tendsto (frozenWorst J h β A) atTop (𝓝 0) := frozenWorst_limit hl J h β A

example : Tendsto (fun s => flowLinear (regionSubsystem J h β κ A) s M)
    atTop (𝓝 (regionXi J h β A id M)) := (proposition_71 J h β κ A hl hk).limit M

example : StateProjection (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) :=
  (proposition_71 J h β κ A hl hk).projection

example : regionXi J h β A id M = ∑ σ, M σ σ •
      pairedGibbs J h β A (regionExtend A σ) (regionExtend A σ) :=
  regionXi_spin_formula J h β A hl M

example : 2 * frozenWorst J h β A t ≤
      mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t ∧
    mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t ≤
      (A.card : ℝ) * Real.exp (-(2*κ)*t) + 2 * frozenWorst J h β A t :=
  (proposition_71 J h β κ A hl hk).distance t ht

example : mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t ≤
      2 * A.card * Real.exp (-(2*κ)*t) + 2 * frozenWorst J h β A t :=
  (proposition_71_v2 J h β κ A hl hk t ht).2

example (ha : A.card = 1) :
    mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t =
      Real.exp (-(2*κ)*t) := singleton_distance J h β κ A hd hl ha hk t ht

example (ha : activeSites A = ∅) :
    regionSubsystem J h β 0 A = 0 ∧ frozenWorst J h β A t = 0 :=
  ⟨empty_regionSubsystem J h β A ha,empty_frozenWorst J h β A ha t ht⟩

example (ha : activeSites A = ∅) :
    regionXi J h β A id M = spinPinch Finset.univ M ∧
    regionXi J h β A (fieldLabel A) M = M := empty_regionXi J h β A ha M

example : Tendsto (fun s => flowLinear (regionSubsystem J h β 0 A) s M)
    atTop (𝓝 (regionXi J h β A (fieldLabel A) M)) :=
  (proposition_72 J h β A hl hj hb).limit M

example : 2 * frozenWorst J h β A t ≤
    mixingDistance (flowLinear (regionSubsystem J h β 0 A)) (regionXi J h β A (fieldLabel A)) t ∧
    mixingDistance (flowLinear (regionSubsystem J h β 0 A)) (regionXi J h β A (fieldLabel A)) t ≤
      3 * ((activeSites A).card : ℝ) * Real.exp (-rateFloor d J h β * t) + 2 * frozenWorst J h β A t :=
  (proposition_72 J h β A hl hj hb).distance t ht

open scoped Classical in
example (τ υ : Spin (TorusSite d L)) (x z : Spin ↥(activeSites A)) :
    regionXi J h β A (fieldLabel A) (Matrix.single (regionJoin A τ x) (regionJoin A υ z) 1) =
      if x = z ∧ frozenField (activeSites A) τ = frozenField (activeSites A) υ then
        pairedGibbs J h β A τ υ else 0 := regionXi_field_formula J h β A hl τ υ x z
end

section
variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L) (A : Finset (TorusSite d L))
example (hl : 3 ≤ L) (hJ : J ≠ 0) (w : ℝ)
    (hw : w ∈ Finset.univ.image (torusLoss J h i)) (y : Bool) :
    jumpOn A (frequencyJump J h i w y) ↔ i ∈ activeSites A :=
  frequencyJump_support J h i hl hJ w hw y A

example : jumpOn A (pauliZ (fun σ : Spin (TorusSite d L) => σ i)) ↔ i ∈ A :=
  dephasingJump_support i A
end


section
open scoped Matrix.Norms.L2Operator
variable {d L R : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
    (τ υ : Spin (TorusSite d L)) (o : TorusSite d L) (hL : 3 ≤ L)
    (hf : frozenField (activeSites A) τ = frozenField (activeSites A) υ)
    (hne : ∃ k ∈ A \ activeSites A, τ k ≠ υ k)

example (x : Spin ↥(activeSites A)) :
    regionSubsystem J h β 0 A (Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1) =
      ∑ i, frozenRate J h β (activeSites A) τ i x •
        (Matrix.single (regionJoin A τ (fullFlip i x)) (regionJoin A υ (fullFlip i x)) 1 -
         Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1) :=
  subsystem_paired_unit J h β A τ υ hf x

example (hl : 3 ≤ L) (t : ℝ) :
    EntryFlow.flow (regionSubsystem J h β 0 A) t (pairedGibbs J h β A τ υ) =
      pairedGibbs J h β A τ υ :=
  pairedGibbs_flow J h β A τ υ hf hl t

example :
    IsState (coherentBoundary J h β A τ υ) ∧
    traceNorm (coherentBoundary J h β A τ υ -
      spinPinch Finset.univ (coherentBoundary J h β A τ υ)) = 1 :=
  coherentBoundary_norm J h β A τ υ hne

example (t : ℝ) :
    let D := regionSubsystem J h β 0 A
    let ρ := coherentBoundary J h β A τ υ
    StationaryState D ρ ∧ EntryFlow.flow D t ρ = ρ ∧
    traceNorm (EntryFlow.flow D t (ρ - spinPinch Finset.univ ρ)) = 1 :=
  coherentBoundary_exact J h β A τ υ hL hf hne t

example (hJ : 0 < J)
    (hf1 : frozenField (activeSites A) τ ≠ frozenField (activeSites A) υ) :
    regionSubsystem J h β 0 A (coherentBoundary J h β A τ υ) ≠ 0 :=
  coherentBoundary_mismatch J h β A τ υ hJ hf1

example (hl : 3 ≤ L) (hJ : 0 < J)
    (hne1 : ∃ k ∈ A \ activeSites A, τ k ≠ υ k) :
    StationaryState (regionSubsystem J h β 0 A) (coherentBoundary J h β A τ υ) ↔
      frozenField (activeSites A) τ = frozenField (activeSites A) υ :=
  coherentBoundary_stationary_iff J h β A τ υ hl hJ hne1

example (hJ : 0 < J) (hd : 0 < d) (hR : 1 ≤ R) (hl : 2*R+3 ≤ L) :
    (∃ τ υ : Spin (TorusSite d L),
      (∃ y ∈ geoBall o R \ activeSites (geoBall o R), τ y ≠ υ y) ∧
      let D := regionSubsystem J h β 0 (geoBall o R)
      let ρ := coherentBoundary J h β (geoBall o R) τ υ
      StationaryState D ρ ∧ ∀ t : ℝ, EntryFlow.flow D t ρ = ρ ∧
        traceNorm (EntryFlow.flow D t (ρ - spinPinch Finset.univ ρ)) = 1) ↔
    R = 1 ∨ 2 ≤ d :=
  coherentBoundary_ball_iff J h β o hJ hd hR hl

example (hk : 0 ≤ κ) (k : ↥A)
    (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask (fun σ τ : Spin ↥A => σ k ≠ τ k)
      (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      Real.exp (-(2*κ)*t) :=
  spinMask_decay J h β κ A hk k O hO t ht

example (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (i : ↥(activeSites A)) (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask (fun σ τ : Spin ↥A => σ (activeIndex A i) ≠ τ (activeIndex A i))
      (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      Real.exp (-rateFloor d J h β*t) :=
  activeMask_decay J h β κ A hL hJ hb hk i O hO t ht

example (hL : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (i : ↥(activeSites A)) (O : Block (Spin ↥A)) (hO : ‖O‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
      regionField A σ i ≠ regionField A τ i)
      (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      2 * Real.exp (-rateFloor d J h β*t) :=
  fieldMask_decay J h β κ A hL hJ hb hk i O hO t ht

end


section
variable {d L R : ℕ} (o : TorusSite d L) (hd : 0 < d) (hR : 1 ≤ R)
    (hl : 2*R+3 ≤ L) (a b : Fin d) (hab : a ≠ b)

example : activeSites (geoBall o R) = geoBall o (R-1) := activeSites_geoBall o hd hR hl

example (x : TorusSite d L) :
    x ∈ geoBall o R \ activeSites (geoBall o R) ↔ torusDepth o x = R :=
  fieldBall_boundary o x hd hl

example : frozenField (activeSites (geoBall o R)) (fieldStripe o a) =
    frozenField (activeSites (geoBall o R)) (fieldStripeFlip o a b R) :=
  fieldStripe_same o a b hab hd hl

example : ∃ y ∈ geoBall o R \ activeSites (geoBall o R),
    fieldStripe o a y ≠ fieldStripeFlip o a b R y :=
  fieldStripe_witness o a b hab hd hl

example (j : TorusSite 1 L) (hr : 2 ≤ R) (σ τ : Spin (TorusSite 1 L))
    (h : frozenField (activeSites (geoBall j R)) σ =
      frozenField (activeSites (geoBall j R)) τ) :
    ∀ x ∈ geoBall j R \ activeSites (geoBall j R), σ x = τ x :=
  fieldLine_injective j hr hl σ τ h

example : (∃ τ υ : Spin (TorusSite d L), frozenField (activeSites (geoBall o R)) τ =
    frozenField (activeSites (geoBall o R)) υ ∧
    ∃ y ∈ geoBall o R \ activeSites (geoBall o R), τ y ≠ υ y) ↔ R = 1 ∨ 2 ≤ d :=
  fieldBall_collision_iff o hd hR hl
end
section
open scoped Matrix.Norms.L2Operator
example {U W : Type} [Fintype U] [DecidableEq U]
    (p : U → W) (A : Block U) (b : ℝ) (hb : 0 ≤ b)
    (hz : ∀ i j, p i ≠ p j → A i j = 0)
    (hc : ∀ i, ∃ B : Block U, ‖B‖ ≤ b ∧ ∀ j k, p j = p i → p k = p i → A j k = B j k) :
    ‖A‖ ≤ b := fiber_norm_le p A b hb hz hc
end
section
open scoped Matrix.Norms.L2Operator
variable {d L : ℕ} (A : Finset (TorusSite d L)) (W : Block (Spin ↥A)) (b : ℝ)

example
    (hs : ∀ k : ↥A, ‖pairMask (fun σ τ : Spin ↥A => σ k ≠ τ k) W‖ ≤ b) :
    ‖W - pairMask (fun σ τ : Spin ↥A => σ = τ) W‖ ≤ (A.card : ℝ) * b := region_spin_telescope A W b hs
example
    (hs : ∀ k : ↥(activeSites A),
      ‖pairMask (fun σ τ : Spin ↥A => σ (activeIndex A k) ≠ τ (activeIndex A k)) W‖ ≤ b)
    (hf : ∀ i : ↥(activeSites A),
      ‖pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
        regionField A σ i ≠ regionField A τ i) W‖ ≤ 2 * b) :
    ‖W - pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
      regionField A σ = regionField A τ) W‖ ≤ 3 * ((activeSites A).card : ℝ) * b := region_field_telescope A W b hs hf
end


section
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L)) (hl : 3 ≤ L)
    {B : Type} [Fintype B] (X : Block (B × Spin ↥A))

example : NormalizedRegionKraus J h β A id := spinLabel_kraus J h β A hl

example : (psd X → psd (amp B (regionXi J h β A id) X)) ∧
    matrixTrace _ (amp B (regionXi J h β A id) X) = matrixTrace _ X :=
  regionXi_cptp J h β κ A id hl (spinLabel_match κ A) X

example : NormalizedRegionKraus J h β A (fieldLabel A) := fieldLabel_kraus J h β A hl

example : (psd X → psd (amp B (regionXi J h β A (fieldLabel A)) X)) ∧
    matrixTrace _ (amp B (regionXi J h β A (fieldLabel A)) X) = matrixTrace _ X :=
  regionXi_cptp J h β 0 A (fieldLabel A) hl (fieldLabel_match A) X
end


section
variable {A B : Type} [Fintype A] [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (dA : A → ℕ) (k : ℕ) (a r : ClockRecord A s)
    (t u : ℝ)

example (e : B ↪ A) : clockClip s e (clockConcat s a r) =
    clockConcat s (clockClip s e a) (clockClip s e r) := clockClip_concat s e a r

example : pushMass (fun z : ClockRecord A s × ClockRecord A s => clockConcat s z.1 z.2)
    (fun z => clockRecordWeight s t z.1 * clockRecordWeight s u z.2) =
    clockRecordWeight s (t+u) := clockConcat_push s t u

example (U : Bool → Spin A) :
    localHistory s p dA k (clockEncode s (clockConcat s a r).2) U ↔
      ∃ W, localHistory s p dA k (clockEncode s a.2) W ∧
        clockFollow s p dA k W (clockEncode s r.2) U :=
  clockFollow_middle s p dA k a r U

example (x : A) (y : ℝ) (Q : ClockJoint A s) (P : ClockPairMass A s)
    (h : ClockPairLaw s p dA k u Q P) (hQ : WindowWitness s p dA k x t y Q)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i σ, p i σ ∈ s) (hu : 0 ≤ u) :
    ∃ z, WindowWitness s p dA k x (t+u) z (clockMergedLaw s P) :=
  h.merged hQ hs h1 hp hu

example {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ q b, CompatibleCubes d J h β t (uInfinity d J h β t) q ∧
      CompatiblePairs d J h β u q b ∧
      CompatibleCubes d J h β (t+u) (uInfinity d J h β (t+u)) (clockMergedCubes b) :=
  uInfinity_two_times hd J h β hJ hβ t u ht hu
end


