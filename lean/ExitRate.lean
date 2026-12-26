import PairKernel
import SpinLabels

/-!
# Exit blocks from a shared heat-bath mark

The input pair has a common label on the shared sites. Sum the output blocks
over all pairs that disagree somewhere on those sites. This retains the
exterior matrix itself, before taking a trace. Physical thresholds lie in
the unit interval, but the linear identity holds for all real thresholds.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open IsingStability.Pilot
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℝ V]

section Blocks
variable {U H : Type} [Fintype U] [Fintype H] [DecidableEq H]

/-- Total exterior block carried by labels outside the good set. -/
def badSum : ((U × H) × (U × H) → V) →ₗ[ℝ] V :=
  columns (fun x => if x.1.2 ≠ x.2.2 then LinearMap.id else 0)

theorem badSum_apply (y : (U × H) × (U × H) → V) :
    badSum y = ∑ x, if x.1.2 ≠ x.2.2 then y x else 0 := by
  change (∑ x, (if x.1.2 ≠ x.2.2 then (LinearMap.id : V →ₗ[ℝ] V) else 0) (y x)) = _
  exact Finset.sum_congr rfl fun x _ => by split <;> rfl

theorem badSum_atom (x : (U × H) × (U × H)) (v : V) :
    badSum (atom x v) = if x.1.2 ≠ x.2.2 then v else 0 := by
  rw [badSum, columns_atom]
  split <;> rfl

end Blocks

variable {C S : Type} [DecidableEq C] [DecidableEq S] [Fintype C] [Fintype S]

/-- A core update never exits. At a shared site exactly the two unequal
outcomes exit, with combined weight equal to the threshold difference. -/
theorem pairGain_exit_block (p : Spin C × Spin S → ℝ) (i : Sum C S)
    (c d : Spin C) (s : Spin S) (v : V) :
    badSum (pairGain p (writeSpin i) (atom ((c,s),(d,s)) v)) =
      (if i.isRight then |p (c,s) - p (d,s)| else 0) • v := by
  rw [pairGain_atom, weighPair_map]
  simp only [weighPair, Fintype.sum_bool, badSum_atom, writeSpin_exit_iff]
  cases i <;> simp [← add_smul, markWeight_disagreement]

/-- Exit flux of a general array of good labels. The kernel is applied to
the embedded array. Its linear loss term would contribute no bad block. -/
theorem pairGain_exit_sum (p : Spin C × Spin S → ℝ) (i : Sum C S)
    (y : (Spin C × Spin C) × Spin S → V) :
    badSum (pairGain p (writeSpin i) (push (fun j => ((j.1.1,j.2),(j.1.2,j.2))) y)) =
      ∑ j, (if i.isRight then |p (j.1.1,j.2) - p (j.1.2,j.2)| else 0) • y j := by
  conv_lhs => rw [← sum_atom y]
  simp only [map_sum, push_atom, pairGain_exit_block]

/-- A real trace functional recovers the scalar rate for a normalized exterior. -/
theorem pairGain_exit_trace (tr : V →ₗ[ℝ] ℝ) (p : Spin C × Spin S → ℝ) (i : Sum C S)
    (c d : Spin C) (s : Spin S) (v : V) (hv : tr v = 1) :
    tr (badSum (pairGain p (writeSpin i) (atom ((c,s),(d,s)) v))) =
      if i.isRight then |p (c,s) - p (d,s)| else 0 := by
  rw [pairGain_exit_block, map_smul, hv, smul_eq_mul, mul_one]

/-- The complete update generator has the same bad output as the gain. -/
theorem pairGain_sub_id_exit_sum (p : Spin C × Spin S → ℝ) (i : Sum C S)
    (y : (Spin C × Spin C) × Spin S → V) :
    let z := push (fun j => ((j.1.1,j.2),(j.1.2,j.2))) y
    badSum (pairGain p (writeSpin i) z - z) =
      ∑ j, (if i.isRight then |p (j.1.1,j.2) - p (j.1.2,j.2)| else 0) • y j := by
  have hz : badSum (push (fun j => ((j.1.1,j.2),(j.1.2,j.2))) y) = 0 := by
    rw [← sum_atom y]
    simp [map_sum, push_atom, badSum_atom]
  dsimp only
  rw [map_sub, pairGain_exit_sum, hz, sub_zero]

end
end IsingStability.Stopped
