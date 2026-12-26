import SpeedGeometry
import ComparisonChart
import HeatTranslation

/-!
# Counting centres with a common torus metric

The diameter bound is proved by injecting signed displacements into a
box, even if the ball wraps. Double counting gives an exact formula for
any real radial profile on the ball, before using the box estimate.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

def geoBall (j : TorusSite d L) (r : ℕ) : Finset (TorusSite d L) :=
  Finset.univ.filter (fun k => torusDepth j k ≤ r)

theorem mem_geoBall (j k : TorusSite d L) (r : ℕ) :
    k ∈ geoBall j r ↔ torusDepth j k ≤ r := by
  simp only [geoBall, Finset.mem_filter, Finset.mem_univ, true_and]

theorem geoBall_symm (j k : TorusSite d L) (r : ℕ) :
    k ∈ geoBall j r ↔ j ∈ geoBall k r := by
  rw [mem_geoBall, mem_geoBall, torusDepth_comm]

theorem geoBall_card_le (j : TorusSite d L) (r : ℕ) :
    (geoBall j r).card ≤ (2*r+1)^d := by
  rw [← torusSite_card, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (comparisonSite (b := 2*r+1) (by omega) j)
  · exact fun _ _ => Finset.mem_univ _
  intro x hx y hy h
  funext i
  apply signedCoord_injective (j i)
  have hx' := signedCoord_bound j x ((mem_geoBall j x r).mp hx) i
  have hy' := signedCoord_bound j y ((mem_geoBall j y r).mp hy) i
  have he := congrArg (fun a : Fin (2*r+1) => (a.val : ℤ)) (congrFun h i)
  simp only [comparisonSite] at he
  rw [reduceCoord_val _ _ (by omega), reduceCoord_val _ _ (by omega)] at he
  split_ifs at he <;> omega

theorem geoBall_sum_exact (r : ℕ) (f : TorusSite d L → ℝ) :
    (∑ j, ∑ k ∈ geoBall j r, f k) =
      ∑ k, ((geoBall k r).card : ℝ) * f k := by
  simp only [geoBall, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext j; rw [torusDepth_comm j k]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem geoBall_sum_le (r : ℕ) (f : TorusSite d L → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ j, ∑ k ∈ geoBall j r, f k) ≤ (((2*r+1)^d : ℕ) : ℝ) * ∑ k, f k := by
  rw [geoBall_sum_exact, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hf k)
  exact_mod_cast geoBall_card_le k r

theorem cyclicReflect_dist (k x y : Fin L) :
    coordDist (cyclicReflect k x) (cyclicReflect k y) = coordDist x y := by
  have hx := cyclicReflect_value k x
  have hy := cyclicReflect_value k y
  unfold coordDist coordGap
  omega

theorem torusTranslation_depth (x o j k : TorusSite d L) :
    torusDepth (torusTranslation x o j) (torusTranslation x o k) = torusDepth j k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change coordDist (cyclicReflect (o i) (cyclicReflect (x i) (j i)))
    (cyclicReflect (o i) (cyclicReflect (x i) (k i))) = _
  rw [cyclicReflect_dist, cyclicReflect_dist]

theorem geoBall_translate (j k : TorusSite d L) (r : ℕ) (w : ℕ → ℝ) :
    ∑ x ∈ geoBall j r, w (torusDepth j x) = ∑ x ∈ geoBall k r, w (torusDepth k x) := by
  have he (x : TorusSite d L) : torusDepth k (torusTranslation j k x) = torusDepth j x := by
    simpa only [torusTranslation_here] using torusTranslation_depth j k j x
  apply Finset.sum_equiv (torusTranslation j k)
  · intro x
    rw [mem_geoBall, mem_geoBall, he]
  · intro x _
    rw [he]

theorem geoBall_card_eq (j k : TorusSite d L) (r : ℕ) :
    (geoBall j r).card = (geoBall k r).card := by
  have h := geoBall_translate j k r (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem geoBall_sum_profile (o : TorusSite d L) (r : ℕ) (w : ℕ → ℝ)
    (f : TorusSite d L → ℝ) :
    (∑ j, ∑ k ∈ geoBall j r, w (torusDepth j k) * f k) =
      (∑ x ∈ geoBall o r, w (torusDepth o x)) * ∑ k, f k := by
  rw [Finset.mul_sum]
  simp only [geoBall, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext j; rw [torusDepth_comm j k]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul]
  exact congrArg (· * f k) (geoBall_translate k o r w)

theorem geoBall_sum_card (o : TorusSite d L) (r : ℕ) (f : TorusSite d L → ℝ) :
    (∑ j, ∑ k ∈ geoBall j r, f k) = ((geoBall o r).card : ℝ) * ∑ k, f k := by
  rw [geoBall_sum_exact, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [geoBall_card_eq k o]

end
end IsingStability.Stopped
