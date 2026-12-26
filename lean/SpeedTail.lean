import FiniteWords

/-!
# The exponential tail in Lemma 4.8

The ordered path estimate only needs the first term. Comparing with
the entire tail recovers the statement used in the manuscript.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def speedTerm (d ℓ : ℕ) (T : ℝ) : ℝ :=
  ((↑(2*d) : ℝ) * T)^ℓ / (ℓ.factorial : ℝ)

def speedTheta (d ℓ : ℕ) (T : ℝ) : ℝ :=
  ∑' m : ℕ, speedTerm d (ℓ+m) T

theorem speedTerm_nonneg (d ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    0 ≤ speedTerm d ℓ T := by
  unfold speedTerm
  positivity

theorem speedTerm_zero (d : ℕ) (T : ℝ) : speedTerm d 0 T = 1 := by
  simp [speedTerm]

theorem speedTerm_hasSum (d : ℕ) (T : ℝ) :
    HasSum (fun m => speedTerm d m T) (Real.exp ((↑(2*d) : ℝ) * T)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ((↑(2*d) : ℝ) * T)

theorem speedTheta_summable (d ℓ : ℕ) (T : ℝ) :
    Summable (fun m : ℕ => speedTerm d (ℓ+m) T) := by
  simpa only [Nat.add_comm ℓ] using
    (summable_nat_add_iff ℓ).mpr (speedTerm_hasSum d T).summable

theorem speedTheta_zero (d : ℕ) (T : ℝ) :
    speedTheta d 0 T = Real.exp ((↑(2*d) : ℝ) * T) := by
  simpa only [speedTheta, Nat.zero_add] using (speedTerm_hasSum d T).tsum_eq

theorem speedTheta_split (d ℓ : ℕ) (T : ℝ) :
    speedTheta d ℓ T = speedTerm d ℓ T + speedTheta d (ℓ+1) T := by
  unfold speedTheta
  rw [(speedTheta_summable d ℓ T).tsum_eq_zero_add, Nat.add_zero]
  simp only [Nat.add_assoc, Nat.add_comm 1]

theorem speedTerm_le_theta (d ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    speedTerm d ℓ T ≤ speedTheta d ℓ T :=
  (speedTheta_summable d ℓ T).le_tsum 0 fun _ _ => speedTerm_nonneg _ _ T hT

theorem speedTerm_lt_theta (d ℓ : ℕ) (T : ℝ) (hd : 0 < d) (hT : 0 < T) :
    speedTerm d ℓ T < speedTheta d ℓ T := by
  have hp : 0 < speedTerm d (ℓ+1) T := by
    unfold speedTerm
    positivity
  rw [speedTheta_split]
  exact lt_add_of_pos_right _ (hp.trans_le (speedTerm_le_theta _ _ _ hT.le))

theorem speedTheta_antitone (d : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    Antitone (fun ℓ => speedTheta d ℓ T) := by
  apply antitone_nat_of_succ_le
  intro ℓ
  rw [speedTheta_split d ℓ]
  exact le_add_of_nonneg_left (speedTerm_nonneg _ _ T hT)

theorem speedTheta_tendsto_zero (d : ℕ) (T : ℝ) :
    Filter.Tendsto (fun ℓ => speedTheta d ℓ T) Filter.atTop (nhds 0) := by
  simpa only [speedTheta, Nat.add_comm] using tendsto_sum_nat_add (fun m => speedTerm d m T)

theorem speedTerm_add_le (d ℓ m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    speedTerm d (ℓ+m) T ≤ speedTerm d ℓ T * speedTerm d m T := by
  have hd := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add ℓ m)
  unfold speedTerm
  rw [pow_add, div_mul_div_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast hd

theorem speedTheta_le_exp_mul (d ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    speedTheta d ℓ T ≤ Real.exp ((↑(2*d) : ℝ) * T) * speedTerm d ℓ T := by
  have he := speedTerm_hasSum d T
  calc
    speedTheta d ℓ T ≤ ∑' m : ℕ, speedTerm d ℓ T * speedTerm d m T :=
      (speedTheta_summable d ℓ T).tsum_le_tsum (fun m => speedTerm_add_le d ℓ m T hT)
        (he.summable.mul_left _)
    _ = _ := by rw [tsum_mul_left, he.tsum_eq, mul_comm]

end
end IsingStability.Stopped
