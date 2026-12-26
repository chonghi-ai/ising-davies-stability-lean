import BackwardComparison
import CutVolterra
import PauliActions
import FlowContraction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# From a generator commutator estimate to propagation

Write P for the observable evolution. At a fixed output Y, propagate
the difference A Y - Y backwards for time h, then forwards again.
Only the forward evolution is used as a contraction. The error after
commuting A past P(-h) has a derivative at zero for two fixed inputs.
This avoids differentiating the norm and does not require integrating
the flow.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

section Flow
variable {U : Type} [Fintype U] [DecidableEq U]

private def backwardDecode : EntryFlow.Coords U →L[ℝ] Block U where
  toFun := EntryFlow.decode
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_matrix
    intro i j
    exact continuous_apply (i,j)

theorem entryFlow_deriv_zero (H : EndBlock U) (Y : Block U) :
    HasDerivAt (fun h => EntryFlow.flow H h Y) (H Y) 0 := by
  have hd := (EntryFlow.exp_deriv (EntryFlow.op H)).clm_apply
    (hasDerivAt_const (0:ℝ) (EntryFlow.encode Y))
  rw [map_zero, add_zero] at hd
  exact backwardDecode.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd

theorem entryFlow_backward_deriv (H : EndBlock U) (Y : Block U) :
    HasDerivAt (fun h => EntryFlow.flow H (-h) Y) (-(H Y)) 0 := by
  have h := (entryFlow_deriv_zero H Y).scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg
    (neg_zero.symm)
  simpa [Function.comp_def] using h

theorem backward_commutator_deriv (H A : EndBlock U) (Y : Block U) :
    HasDerivAt (fun h => EntryFlow.flow H (-h) (A Y) - A (EntryFlow.flow H (-h) Y))
      (A (H Y) - H (A Y)) 0 := by
  have ha := (LinearMap.toContinuousLinearMap A).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (entryFlow_backward_deriv H Y)
  apply ((entryFlow_backward_deriv H (A Y)).sub ha).congr_deriv
  change -(H (A Y)) - A (-(H Y)) = _
  rw [map_neg]
  abel

/-- The first-order norm bound does not require any smoothness of the norm. -/
theorem backward_commutator_bound (H A : EndBlock U) (Y : Block U)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖EntryFlow.flow H (-h) (A Y) - A (EntryFlow.flow H (-h) Y)‖ ≤
        h * (‖A (H Y) - H (A Y)‖ + ε) := by
  have ht := (backward_commutator_deriv H A Y).tendsto_slope_zero_right.norm
  have he := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [he, eventually_mem_nhdsWithin] with h hh hp
  have hpos : 0 < h := hp
  simp only [zero_add, neg_zero, entryFlow_at_zero, sub_self, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hpos] at hh
  exact (inv_mul_le_iff₀ hpos).mp hh.le

variable (D : EndBlock U) (hD : IsGKLS D)

include hD in
theorem backward_oscillation (A : EndBlock U) (Y : Block U) (h : ℝ) (hh : 0 ≤ h) :
    ‖A Y - Y‖ -
      ‖A (EntryFlow.flow (observableDual D) (-h) Y) - EntryFlow.flow (observableDual D) (-h) Y‖ ≤
    ‖EntryFlow.flow (observableDual D) (-h) (A Y) - A (EntryFlow.flow (observableDual D) (-h) Y)‖ := by
  have hc := flow_contraction D hD h hh (EntryFlow.flow (observableDual D) (-h) (A Y - Y))
  rw [← EntryFlow.add, add_neg_cancel, entryFlow_at_zero] at hc
  have hs : EntryFlow.flow (observableDual D) (-h) (A Y - Y) =
      EntryFlow.flow (observableDual D) (-h) (A Y) - EntryFlow.flow (observableDual D) (-h) Y := by
    simp only [← flowDual_eq_exp D hD, map_sub]
  rw [hs] at hc
  exact sub_le_iff_le_add.mpr (hc.trans (norm_sub_le_norm_sub_add_norm_sub _ _ _))

include hD in
theorem osc_increment (A : EndBlock U) (O : Block U) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let H := observableDual D
    let Y := EntryFlow.flow H t O
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖A Y - Y‖ - ‖A (EntryFlow.flow H (t-h) O) - EntryFlow.flow H (t-h) O‖ ≤
        h * (‖A (H Y) - H (A Y)‖ + ε) := by
  intro H Y
  filter_upwards [backward_commutator_bound H A Y ε hε, eventually_mem_nhdsWithin] with h hb hp
  rw [sub_eq_neg_add t h, EntryFlow.add]
  exact (backward_oscillation D hD A Y h (le_of_lt (show 0 < h from hp))).trans hb

end Flow

variable {V : Type} [Fintype V] [DecidableEq V] (D : EndBlock (Spin V)) (hD : IsGKLS D)
  (M : Matrix V V ℝ) (hM : ∀ i j, 0 ≤ M i j)
  (hc : ∀ i O,
    ‖spinAd i false (observableDual D O) - observableDual D (spinAd i false O)‖ +
      ‖spinAd i true (observableDual D O) - observableDual D (spinAd i true O)‖ ≤
      ∑ l, M i l * fullQ l O)

include hD hc in
theorem fullQ_increment (O : Block (Spin V)) (t : ℝ) (i : V) (ε : ℝ) (hε : 0 < ε) :
    let Y := EntryFlow.flow (observableDual D) t O
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      fullQ i Y - fullQ i (EntryFlow.flow (observableDual D) (t-h) O) ≤
        h * ((∑ l, M i l * fullQ l Y) + ε) := by
  intro Y
  filter_upwards [osc_increment D hD (spinAd i false) O t (ε/2) (half_pos hε),
    osc_increment D hD (spinAd i true) O t (ε/2) (half_pos hε), eventually_mem_nhdsWithin]
    with h hx hz hp
  rw [fullQ_spinAd, fullQ_spinAd i (EntryFlow.flow _ (t-h) O), add_sub_add_comm]
  refine (add_le_add hx hz).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (show 0 < h from hp))
  rw [add_add_add_comm, add_halves]
  exact add_le_add (hc i Y) le_rfl

include hD hM hc in
theorem flow_propagate (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin V)) (i : V) :
    fullQ i (EntryFlow.flow (observableDual D) T O) ≤ ∑ j, propExp M T i j * fullQ j O := by
  have h := backward_comparison M hM T hT
    (fun t j => fullQ j (EntryFlow.flow (observableDual D) t O))
    (flow_fullQ_continuous _ O) (fun t _ _ => fullQ_increment D hD M hc O t) i
  rw [entryFlow_at_zero] at h
  exact h

end
end IsingStability.Stopped
