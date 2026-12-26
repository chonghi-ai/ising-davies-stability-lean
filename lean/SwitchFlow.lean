import FlowBackward

/-!
# Simultaneous comparison with a finite family of contractive flows

At a fixed final time, compare both backward steps on the full output.
Only the forward cut step is used as a contraction. The derivative of
the difference at step zero sees the generator difference on the full
output. Sum the resulting slopes before passing to the limit.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

theorem fullX_change {V : Type} [Fintype V] [DecidableEq V] (j : V) (Y Z : Block (Spin V)) :
    fullX j Y ≤ fullX j Z + 2 * ‖Y - Z‖ := by
  let A := spinAd j false
  change ‖A Y - Y‖ ≤ ‖A Z - Z‖ + _
  have he : A Y - Y = A Z - Z + (A (Y - Z) - (Y - Z)) := by rw [map_sub]; abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  rw [spinAd_norm, two_mul]

variable {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U)

/-- One cut flow, with arbitrary present outputs Y and Z. -/
theorem switch_step (B : EndBlock U) (hB : IsGKLS B) (Y Z : Block U)
    (h : ℝ) (hh : 0 ≤ h) :
    ‖Y-Z‖ - ‖EntryFlow.flow (observableDual D) (-h) Y -
        EntryFlow.flow (observableDual B) (-h) Z‖ ≤
      ‖EntryFlow.flow (observableDual B) (-h) Y - EntryFlow.flow (observableDual D) (-h) Y‖ := by
  have hc := flow_contraction B hB h hh (EntryFlow.flow (observableDual B) (-h) (Y-Z))
  rw [← EntryFlow.add, add_neg_cancel, entryFlow_at_zero] at hc
  have he : EntryFlow.flow (observableDual B) (-h) (Y-Z) =
      EntryFlow.flow (observableDual B) (-h) Y - EntryFlow.flow (observableDual B) (-h) Z := by
    simp only [← flowDual_eq_exp B hB, map_sub]
  rw [he] at hc
  exact sub_le_iff_le_add.mpr (hc.trans (norm_sub_le_norm_sub_add_norm_sub _ _ _))

private theorem slope_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {u v : X} (hd : HasDerivAt f (-v - -u) (0 : ℝ)) (h0 : f 0 = 0) :
    Tendsto (fun h : ℝ => 2 * ‖h⁻¹ • f h‖) (𝓝[>] 0) (𝓝 (2 * ‖u - v‖)) := by
  simpa only [zero_add, h0, sub_zero, neg_sub_neg] using
    hd.tendsto_slope_zero_right.norm.const_mul 2

theorem switch_slope (B : EndBlock U) (Y : Block U) :
    Tendsto (fun h : ℝ => 2 * ‖h⁻¹ • (EntryFlow.flow (observableDual B) (-h) Y -
      EntryFlow.flow (observableDual D) (-h) Y)‖) (𝓝[>] 0)
      (𝓝 (2 * ‖observableDual D Y - observableDual B Y‖)) := by
  refine slope_norm (f := fun h => EntryFlow.flow (observableDual B) (-h) Y -
    EntryFlow.flow (observableDual D) (-h) Y)
    ((entryFlow_backward_deriv (observableDual B) Y).sub
      (entryFlow_backward_deriv (observableDual D) Y)) ?_
  simp only [neg_zero, entryFlow_at_zero, sub_self]

variable {I : Type} [Fintype I] (E : I → EndBlock U)

def switchSource (Y : Block U) : ℝ :=
  ∑ j, 2 * ‖observableDual D Y - observableDual (E j) Y‖

def switchCost (O : Block U) (t : ℝ) : ℝ :=
  ∑ j, 2 * ‖EntryFlow.flow (observableDual D) t O - EntryFlow.flow (observableDual (E j)) t O‖

theorem switchCost_zero (O : Block U) : switchCost D E O 0 = 0 := by
  simp [switchCost, entryFlow_at_zero]

theorem switchCost_continuous (O : Block U) : Continuous (switchCost D E O) := by
  have hc (B : EndBlock U) : Continuous (fun t => EntryFlow.flow B t O) := by
    apply continuous_matrix
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((EntryFlow.evaluate O i j).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (EntryFlow.op B) t)).continuousAt
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((hc _).sub (hc _)).norm

theorem switch_increment (hE : ∀ j, IsGKLS (E j)) (O : Block U) (t ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), switchCost D E O t - switchCost D E O (t-h) ≤
      h * (switchSource D E (EntryFlow.flow (observableDual D) t O) + ε) := by
  let Y := EntryFlow.flow (observableDual D) t O
  have ht := tendsto_finsetSum Finset.univ (fun j _ => switch_slope D (E j) Y)
  have hb := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hb, eventually_mem_nhdsWithin] with h hh hp
  have hpos : 0 < h := hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh.le hpos.le)
  unfold switchCost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sub_eq_neg_add t h, EntryFlow.add, EntryFlow.add (observableDual (E j)), ← mul_sub,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, mul_left_comm h,
    mul_inv_cancel_left₀ hpos.ne']
  exact mul_le_mul_of_nonneg_left (switch_step D _ (hE j) Y _ h hpos.le) (by norm_num)

end
end IsingStability.Stopped
