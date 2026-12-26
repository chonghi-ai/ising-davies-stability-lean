import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential column estimate used in equation (4.14)

A single nonnegative matrix acts on all centres. Its columns are
bounded by m, so the columns of its powers are bounded by m^n.
Comparing coefficients of the matrix and scalar exponential series
gives the required uniform bound, including time zero.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
  (hM : ∀ i j, 0 ≤ M i j) (m : ℝ) (hm : 0 ≤ m) (hc : ∀ j, ∑ i, M i j ≤ m)

def propExp (t : ℝ) : Matrix V V ℝ := NormedSpace.exp (t • M)

open scoped Matrix.Norms.Operator in
theorem propExp_hasSum (t : ℝ) (i j : V) :
    HasSum (fun n : ℕ => (t ^ n / n.factorial) * (M ^ n) i j) (propExp M t i j) := by
  have hs := Matrix.hasSum_iff.mp
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)) i j
  simpa only [propExp, smul_pow, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_left_comm, mul_assoc] using! hs

include hM in
theorem propPow_nonneg (n : ℕ) (i j : V) : 0 ≤ (M ^ n) i j := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hM i k) (ih k)

include hM hm hc in
theorem propPow_column (n : ℕ) (j : V) : ∑ i, (M ^ n) i j ≤ m ^ n := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hm)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc k) (propPow_nonneg M hM n k j)

include hM hm hc in
theorem propExp_column (t : ℝ) (ht : 0 ≤ t) (j : V) :
    ∑ i, propExp M t i j ≤ Real.exp (m * t) := by
  have hs := hasSum_sum
    (f := fun i (n : ℕ) => (t ^ n / n.factorial) * (M ^ n) i j)
    (s := Finset.univ) (fun i _ => propExp_hasSum M t i j)
  rw [Real.exp_eq_exp_ℝ]
  refine hasSum_le ?_ hs (NormedSpace.expSeries_div_hasSum_exp (m * t))
  intro n
  rw [← Finset.mul_sum, mul_pow, mul_comm (m ^ n), ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (propPow_column M hM m hm hc n j) (by positivity)

include hM in
theorem propExp_time_mono (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (i j : V) :
    propExp M s i j ≤ propExp M t i j := by
  refine hasSum_le ?_ (propExp_hasSum M s i j) (propExp_hasSum M t i j)
  intro n
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst n) (by positivity))
    (propPow_nonneg M hM n i j)

include hM in
theorem propExp_entry_nonneg (t : ℝ) (ht : 0 ≤ t) (i j : V) : 0 ≤ propExp M t i j := by
  refine hasSum_le ?_ hasSum_zero (propExp_hasSum M t i j)
  intro n
  exact mul_nonneg (by positivity) (propPow_nonneg M hM n i j)

include hM in
theorem propExp_mono (m : ℝ) (_hm : 0 ≤ m) (_hc : ∀ j, ∑ i, M i j ≤ m)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (i j : V) :
    propExp M s i j ≤ propExp M t i j := propExp_time_mono M hM s t hs hst i j

include hM in
theorem propExp_nonneg (m : ℝ) (_hm : 0 ≤ m) (_hc : ∀ j, ∑ i, M i j ≤ m)
    (t : ℝ) (ht : 0 ≤ t) (i j : V) : 0 ≤ propExp M t i j :=
  propExp_entry_nonneg M hM t ht i j

end
end IsingStability.Stopped
