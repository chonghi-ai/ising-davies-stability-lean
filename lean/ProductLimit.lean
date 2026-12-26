import StoppedDerivative

/-!
# Operator norm convergence for the finite update scheme

A step tangent at zero to an exponential suffices. We telescope the powers
without commuting the two operators. The proof needs only an o(t) local
error, and works for the zero space as well.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

section Algebra
variable {E : Type} [NormedRing E]

/-- A telescoping estimate for two noncommuting one-step operators. -/
theorem product_power_bound (h1 : ‖(1 : E)‖ ≤ 1) (P Q : E) {r : ℝ} (hr : 1 ≤ r)
    (hp : ‖P‖ ≤ r) (hq : ‖Q‖ ≤ r) (n : ℕ) :
    ‖P^n - Q^n‖ ≤ n * ‖P-Q‖ * r^n := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hpow (k : ℕ) : ‖Q^k‖ ≤ r^k := by
    induction k with
    | zero => simpa only [pow_zero] using h1
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hq (norm_nonneg _) (pow_nonneg hr0 _))
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : P^(n+1) - Q^(n+1) = (P^n - Q^n) * P + Q^n * (P - Q) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [hid]
    have hq' : ‖Q^n‖ ≤ r^n * r :=
      (hpow n).trans (le_mul_of_one_le_right (pow_nonneg hr0 _) hr)
    calc
      _ ≤ ‖(P^n - Q^n)*P‖ + ‖Q^n * (P - Q)‖ := norm_add_le _ _
      _ ≤ n * ‖P-Q‖ * r^n * r + (r^n * r) * ‖P-Q‖ :=
        add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul ih hp (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _)))
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

variable [NormedAlgebra ℝ E]

theorem tangent_step_bound (h1 : ‖(1 : E)‖ ≤ 1) {f : ℝ → E} {A : E}
    (h0 : f 0 = 1) (hd : HasDerivAt f A 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → ‖f t‖ ≤ Real.exp (t * (‖A‖ + 1)) := by
  filter_upwards [hd.isLittleO.def (show (0:ℝ) < 1 by exact one_pos)] with t ht
  intro ht0
  simp only [h0, sub_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg ht0] at ht
  have hid : f t = (f t - 1 - t • A) + t • A + 1 := by abel
  calc
    ‖f t‖ = ‖(f t - 1 - t • A) + t • A + 1‖ := congrArg norm hid
    _ ≤ ‖(f t - 1 - t • A) + t • A‖ + ‖(1:E)‖ := norm_add_le _ _
    _ ≤ t + ‖t • A‖ + 1 :=
      add_le_add ((norm_add_le _ _).trans (add_le_add_left ht _)) h1
    _ = t * (‖A‖ + 1) + 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]; ring
    _ ≤ _ := Real.add_one_le_exp _

variable [CompleteSpace E]

theorem product_exact_pow (A : E) (t : ℝ) (n : ℕ) :
    NormedSpace.exp (t • A) ^ n = NormedSpace.exp (((n : ℝ) * t) • A) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, EntryFlow.exp_add]

/-- Convergence in the norm of the algebra, including at T = 0. -/
theorem tangent_product_limit (h1 : ‖(1 : E)‖ ≤ 1) (f : ℝ → E) (A : E)
    (h0 : f 0 = 1) (hd : HasDerivAt f A 0) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => f (T/n) ^ n) atTop (𝓝 (NormedSpace.exp (T • A))) := by
  let g : ℝ → E := fun t => NormedSpace.exp (t • A)
  have hg0 : g 0 = 1 := by simp [g]
  have hgd : HasDerivAt g A 0 := EntryFlow.exp_deriv A
  have hdif := (hd.sub hgd).isLittleO
  simp only [Pi.sub_apply, h0, hg0, sub_self, sub_zero, smul_zero] at hdif
  let C := ‖A‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / ((T + 1) * Real.exp (T*C))
  have hδ : 0 < δ := by unfold δ; positivity
  have hlim := tendsto_const_div_atTop_nhds_zero_nat T
  filter_upwards [eventually_gt_atTop (0:ℕ), hlim.eventually (tangent_step_bound h1 h0 hd),
    hlim.eventually (tangent_step_bound h1 hg0 hgd), hlim.eventually (hdif.def hδ)]
    with n hn hf hg her
  let t := T / (n:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hnt : n * t = T := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hpow : g t ^ n = NormedSpace.exp (T • A) := by
    rw [show g t = NormedSpace.exp (t • A) by rfl, product_exact_pow, hnt]
  have hloc : ‖f t - g t‖ ≤ δ*t := by
    change ‖f t - g t‖ ≤ δ * ‖t‖ at her
    rw [Real.norm_eq_abs, abs_of_nonneg ht] at her
    exact her
  have hbound := product_power_bound h1 (f t) (g t)
    (Real.one_le_exp (mul_nonneg ht hC)) (hf ht) (hg ht) n
  rw [← Real.exp_natCast_mul, ← mul_assoc, hnt] at hbound
  rw [dist_eq_norm, ← hpow]
  calc
    _ ≤ n * ‖f t - g t‖ * Real.exp (T*C) := hbound
    _ ≤ n * (δ*t) * Real.exp (T*C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg _))
        (Real.exp_pos _).le
    _ = δ*T * Real.exp (T*C) := by rw [mul_left_comm, hnt]
    _ < δ*(T+1) * Real.exp (T*C) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (lt_add_one _) hδ) (Real.exp_pos _)
    _ = ε := by rw [mul_assoc]; exact div_mul_cancel₀ ε (by positivity)

end Algebra

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem split_limit (B D : X →L[ℝ] X) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => ((1 + (T/(n:ℝ)) • B) * NormedSpace.exp ((T/(n:ℝ)) • D)) ^ n)
      atTop (𝓝 (NormedSpace.exp (T • (B+D)))) := by
  apply tangent_product_limit (E := X →L[ℝ] X) ContinuousLinearMap.norm_id_le
    (fun t : ℝ => (1 + t • B) * NormedSpace.exp (t • D)) (B+D) _ _ T hT
  · simp
  · have hb := ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add (1 : X →L[ℝ] X)
    exact (hb.mul (EntryFlow.exp_deriv D)).congr_deriv (by simp)

theorem euler_limit (B : X →L[ℝ] X) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => (1 + (T/(n:ℝ)) • B) ^ n)
      atTop (𝓝 (NormedSpace.exp (T • B))) := by
  simpa only [smul_zero, NormedSpace.exp_zero, mul_one, add_zero] using
    split_limit B 0 T hT

end
end IsingStability.Stopped
