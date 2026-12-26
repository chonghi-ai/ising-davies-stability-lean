import DampedIncrement
import ScalarBarrier
import PositiveTraceNorm
import ObservableNorm

/-!
# Contraction on the entire observable algebra with arbitrary positive damping

The damping matrix need not commute with the generator or the
observable. Only a single small contraction step is diagonalized.
The exponential is that of the sum, as in equation (3.2).
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem psd_damping_step (H : Block U) (hp : psd H) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖(1 : Block U) - r • H‖ ≤ 1 := by
  have h : H.IsHermitian := hp.1
  let V := star h.eigenvectorUnitary
  have hd : Unitary.conjStarAlgAut ℂ _ V H =
      Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  filter_upwards [damping_step_norm _ (psd_eigenvalue_nonneg H hp h)] with r hr
  rw [← opNorm_conj_unitary V, map_sub, map_one, ← Complex.coe_smul, map_smul, hd,
    Complex.coe_smul]
  exact hr

def dampedGenerator (M : EndBlock U) (H : Block U) : EndBlock U where
  toFun O := observableDual M O - (H * O + O * H)
  map_add' X Y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    ← smul_sub, RingHom.id_apply]

theorem damped_contraction (M : EndBlock U) (hm : IsGKLS M) (H : Block U) (hp : psd H)
    (T : ℝ) (hT : 0 ≤ T) (O : Block U) :
    ‖EntryFlow.flow (dampedGenerator M H) T O‖ ≤ ‖O‖ := by
  let D := dampedGenerator M H
  let g := fun t => EntryFlow.flow D t O
  have hc : Continuous g := by
    apply continuous_matrix
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((EntryFlow.evaluate O i j).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (EntryFlow.op D) t)).continuousAt
  have h0 : g 0 = O := entryFlow_at_zero _ _
  refine backward_barrier T hT (fun t => ‖g t‖) (fun _ => ‖O‖) (fun _ => 0)
    hc.norm (fun _ => hasDerivAt_const _ _) (by rw [h0]) ?_
  intro t _ _ η hη
  have hg : HasDerivAt (fun r => g (t-r)) (-(D (g t))) 0 := by
    apply (entryFlow_backward_deriv D (g t)).congr_of_eventuallyEq
    refine Eventually.of_forall fun r => ?_
    dsimp only [g]
    rw [sub_eq_neg_add, EntryFlow.add]
  have hi := damped_increment_of_step M hm H (psd_damping_step H hp) 0 g t 0
    (by rw [zero_smul, sub_zero, add_zero]; exact hg) η hη
  simpa only [norm_zero, zero_mul, sub_zero] using hi

theorem damped_map_bound (M : EndBlock U) (hm : IsGKLS M) (H : Block U) (hp : psd H)
    (T : ℝ) (hT : 0 ≤ T) :
    inducedNorm (flowLinear (dampedGenerator M H) T) ≤ 1 :=
  inducedNorm_le _ _ zero_le_one (fun O => by
    rw [flowLinear_apply, one_mul]
    exact damped_contraction M hm H hp T hT O)

end
end IsingStability.Stopped
