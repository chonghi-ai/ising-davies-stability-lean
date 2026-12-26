import DampedBarrier
import DampedIncrement
import OddSite

/-! # Decay of a linear projection with no forcing -/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem mask_damped_decay (D P M : EndBlock U) (hM : IsGKLS M) (a : U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (α : ℝ)
    (he : ∀ Y, P (D Y) = observableDual M (P Y) -
      (Matrix.diagonal (fun i => (a i : ℂ)) * P Y + P Y * Matrix.diagonal (fun i => (a i : ℂ))) -
      α • P Y)
    (O : Block U) (T : ℝ) (hT : 0 ≤ T) :
    ‖P (EntryFlow.flow D T O)‖ ≤ Real.exp (-α*T) * ‖P O‖ := by
  let g (s : ℝ) := P (EntryFlow.flow D s O)
  have hc : Continuous (fun s => EntryFlow.flow D s O) := by
    apply continuous_matrix
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((EntryFlow.evaluate O i j).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (EntryFlow.op D) t)).continuousAt
  have hg : Continuous (fun s => ‖g s‖) := (P.toContinuousLinearMap.continuous.comp hc).norm
  have hf : g 0 = P O := by simp [g,entryFlow_at_zero]
  rw [← hf]
  apply damped_decay α T hT _ hg
  intro t _ _ ε hε
  have hy : HasDerivAt (fun r => EntryFlow.flow D (t-r) O)
      (-(D (EntryFlow.flow D t O))) 0 := by
    apply (entryFlow_backward_deriv D _).congr_of_eventuallyEq
    refine Eventually.of_forall fun r => ?_
    change EntryFlow.flow D (t-r) O = _
    rw [sub_eq_neg_add, EntryFlow.add]
  have h := P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) hy
  change HasDerivAt (fun r => g (t-r)) (P (-(D (EntryFlow.flow D t O)))) 0 at h
  rw [map_neg,he] at h
  simpa only [norm_zero] using damped_increment M hM a ha α g t 0
    (by rw [add_zero]; exact h) ε hε

end
end IsingStability.Stopped

