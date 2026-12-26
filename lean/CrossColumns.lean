import BallCounting
import ExpColumns

/-!
# The common propagation envelope and equation (4.14)

All centres use one matrix. We sum over its output sites first, so
only the column bound enters. For a single input site we retain the
actual torus ball size before passing to the uniform box bound.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (M : Matrix (TorusSite d L) (TorusSite d L) ℝ)
  (hM : ∀ i j, 0 ≤ M i j) (m : ℝ) (hm : 0 ≤ m) (hc : ∀ j, ∑ i, M i j ≤ m)

def propEnvelope (T : ℝ) (q : TorusSite d L → ℝ) (k : TorusSite d L) : ℝ :=
  ∑ l, propExp M T k l * q l

include hM in
theorem propEnvelope_nonneg (T : ℝ) (hT : 0 ≤ T) (q : TorusSite d L → ℝ)
    (hq : ∀ k, 0 ≤ q k) (k : TorusSite d L) : 0 ≤ propEnvelope M T q k :=
  Finset.sum_nonneg fun l _ => mul_nonneg (propExp_entry_nonneg M hM T hT k l) (hq l)

include hM in
theorem propEnvelope_mono (s T : ℝ) (hs : 0 ≤ s) (hst : s ≤ T) (q : TorusSite d L → ℝ)
    (hq : ∀ k, 0 ≤ q k) (k : TorusSite d L) :
    propEnvelope M s q k ≤ propEnvelope M T q k :=
  Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (propExp_time_mono M hM s T hs hst k l) (hq l)

include hM hm hc in
theorem propEnvelope_sum (T : ℝ) (hT : 0 ≤ T) (q : TorusSite d L → ℝ)
    (hq : ∀ k, 0 ≤ q k) :
    (∑ k, propEnvelope M T q k) ≤ Real.exp (m * T) * ∑ k, q k := by
  unfold propEnvelope
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (propExp_column M hM m hm hc T hT l) (hq l)

include hM hm hc in
theorem cross_column_card (T : ℝ) (hT : 0 ≤ T) (R : ℕ) (l : TorusSite d L) :
    (∑ j, ∑ k ∈ geoBall j R, propExp M T k l) ≤
      ((geoBall l R).card : ℝ) * Real.exp (m * T) := by
  rw [geoBall_sum_card l R (fun k => propExp M T k l)]
  exact mul_le_mul_of_nonneg_left (propExp_column M hM m hm hc T hT l) (by positivity)

include hM hm hc in
theorem cross_column (T : ℝ) (hT : 0 ≤ T) (R : ℕ) (l : TorusSite d L) :
    (∑ j, ∑ k ∈ geoBall j R, propExp M T k l) ≤
      (((2 * R + 1)^d : ℕ) : ℝ) * Real.exp (m * T) := by
  refine (cross_column_card M hM m hm hc T hT R l).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact_mod_cast geoBall_card_le l R

end
end IsingStability.Stopped
