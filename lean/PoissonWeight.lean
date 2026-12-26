import SpeedTail

/-!
# Poisson masses at a prescribed mean
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def poissonWeight (v : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-v) * v^n / (n.factorial:ℝ)

theorem poisson_weight_nonneg (v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    0 ≤ poissonWeight v n := by
  unfold poissonWeight
  positivity

theorem poisson_weight_sum (v : ℝ) : HasSum (poissonWeight v) 1 := by
  have hh : HasSum (fun n : ℕ => v^n / (n.factorial:ℝ)) (Real.exp v) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp v
  have h := hh.mul_left (Real.exp (-v))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun _ => mul_div_assoc _ _ _

end
end IsingStability.Stopped
