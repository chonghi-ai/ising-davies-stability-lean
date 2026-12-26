import PoissonWeight
import SpeedBinomial

/-!
# Exact Poisson averages of the ordered-path probabilities' upper bounds

Conditioning on the event count gives a binomial coefficient. Its
Poisson average is an exact factorial moment, including at time zero.
A backward path has one fewer neighbour choice than a forward path.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem poisson_choose_shift (v : ℝ) (n k : ℕ) :
    poissonWeight v (n+k) * ((n+k).choose k:ℝ) =
      poissonWeight v n * (v^k / (k.factorial:ℝ)) := by
  have he : ((n+k).choose k:ℝ) * n.factorial * k.factorial = (n+k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  unfold poissonWeight
  rw [pow_add]
  field_simp
  rw [← he]
  ring

theorem poisson_choose (v : ℝ) (k : ℕ) :
    HasSum (fun n => poissonWeight v n * (n.choose k:ℝ)) (v^k / (k.factorial:ℝ)) := by
  apply (hasSum_nat_add_iff' k).mp
  have hz : ∑ n ∈ Finset.range k, poissonWeight v n * (n.choose k:ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, mul_zero]
  rw [hz, sub_zero]
  have h := (poisson_weight_sum v).mul_right (v^k / (k.factorial:ℝ))
  rw [one_mul] at h
  exact h.congr_fun fun n => poisson_choose_shift v n k

theorem poisson_forward_moment (D k : ℕ) (r t : ℝ) (hr : 0 < r) :
    HasSum (fun n : ℕ => poissonWeight (r*t) n * speedBin D false n k (1/r))
      (((D:ℝ)*t)^k / (k.factorial:ℝ)) := by
  have h := (poisson_choose (r*t) k).mul_right ((D:ℝ)^k * (1/r)^k)
  have he : (r*t)^k / (k.factorial:ℝ) * ((D:ℝ)^k * (1/r)^k) =
      ((D:ℝ)*t)^k / (k.factorial:ℝ) := by
    rw [div_mul_eq_mul_div, ← mul_pow, ← mul_pow, show r*t*((D:ℝ)*(1/r)) = D*t by
      field_simp]
  rw [he] at h
  apply h.congr_fun
  intro n
  rw [speedBin, show routeCount D false k = D^k from rfl, Nat.cast_pow]
  ring

theorem poisson_moment (D k : ℕ) (hk : 1 ≤ k) (hD : 0 < D) (r t : ℝ) (hr : 0 < r) :
    HasSum (fun n : ℕ => poissonWeight (r*t) n * speedBin D true n k (1/r))
      (((D:ℝ)*t)^k / (k.factorial:ℝ) / (D:ℝ)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine ((poisson_forward_moment D (j+1) r t hr).div_const (D:ℝ)).congr_fun ?_
  intro n
  rw [eq_div_iff (by positivity : (D:ℝ) ≠ 0), mul_assoc, speedBin_back_mul]

theorem poisson_gap_bound (D k : ℕ) (hk : 1 ≤ k) (hD : 0 < D) (r t : ℝ)
    (hr : 0 < r) (ht : 0 ≤ t) (f g : ℕ → ℝ) (x y : ℝ)
    (hx : HasSum (fun n => poissonWeight (r*t) n * f n) x)
    (hy : HasSum (fun n => poissonWeight (r*t) n * g n) y)
    (hfg : ∀ n, |f n-g n| ≤ speedBin D true n k (1/r)) :
    |x-y| ≤ ((D:ℝ)*t)^k / (k.factorial:ℝ) / (D:ℝ) := by
  have hs := poisson_moment D k hk hD r t hr
  have hw (n : ℕ) : 0 ≤ poissonWeight (r*t) n := by
    unfold poissonWeight
    positivity
  apply abs_sub_le_iff.mpr
  constructor
  · apply hasSum_le _ (hx.sub hy) hs
    intro n
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp (hfg n)).1 (hw n)
  · apply hasSum_le _ (hy.sub hx) hs
    intro n
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp (hfg n)).2 (hw n)

end
end IsingStability.Stopped
