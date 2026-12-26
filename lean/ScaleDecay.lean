import LiveCoefficient
import IterateFlow

/-!
# Volume versus time in the finite-size criterion

A positive margin below the critical logarithmic coefficient suffices.
The hypotheses are eventual, so a bound along any unbounded sequence
of comparison sizes can also be used by restriction of the estimates.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem linear_box_bound (d s n : ℕ) (hn : 1 ≤ n) :
    boxVol d (s*n) ≤ boxVol d s * (n:ℝ)^d := by
  have h : 2*(s*n)+1 ≤ (2*s+1)*n := by
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left hn _
  unfold boxVol
  have h' := Nat.pow_le_pow_left h d
  rw [mul_pow] at h'
  exact_mod_cast h'

theorem margin_eventually_le (u : ℕ → ℝ) (r : ℝ)
    (hb : ∀ᶠ n in atTop, u n * Real.log (n:ℝ) / (n:ℝ) ≤ r) :
    ∀ᶠ n : ℕ in atTop, u n ≤ (n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hb, ht.eventually_ge_atTop r, ht.eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with n h hr hl hn
  have hn' : 0 < (n:ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ hl).mp
  exact ((div_le_iff₀ hn').mp h).trans
    ((mul_le_mul_of_nonneg_right hr hn'.le).trans_eq (mul_comm _ _))

theorem scale_margin (d : ℕ) (u : ℕ → ℝ)
    (ho : Tendsto (fun n : ℕ => u n * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ (d:ℝ)*r < c ∧ ∀ᶠ n in atTop, u n * Real.log (n:ℝ) / (n:ℝ) ≤ r := by
  have hr : 0 < c / ((d:ℝ) + 1) := by positivity
  refine ⟨_,hr,?_,(ho.eventually (gt_mem_nhds hr)).mono (fun _ h => h.le)⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (d:ℝ) + 1)]
  linarith only [hc]

theorem slow_eventually_le (u : ℕ → ℝ) (_hp : ∀ᶠ n in atTop, 0 < u n)
    (ho : Tendsto (fun n : ℕ => u n * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, u n ≤ (n:ℝ) :=
  margin_eventually_le u 1 ((ho.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le))

/-- Pointwise estimate. Its exponent is negative whenever d r < c. -/
theorem scaled_exp_box_le (d s n : ℕ) (hn : 1 ≤ n) (u r c : ℝ) (hu : 0 < u)
    (hr : 0 < r) (hc : 0 < c) (hb : u * Real.log (n:ℝ) / (n:ℝ) ≤ r) :
    boxVol d (s*n) * Real.exp (-(c/u)*(n:ℝ)) ≤
      boxVol d s * Real.exp (Real.log (n:ℝ) * ((d:ℝ) - c/r)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have h : Real.log (n:ℝ) * (c/r) ≤ c/u * (n:ℝ) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hr hu]
    exact (show Real.log (n:ℝ)*c*u = c*(u*Real.log (n:ℝ)) by ring).le.trans
      ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hn').mp hb) hc.le).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_right (linear_box_bound d s n hn)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (boxVol_pos d s).le
  rw [show (n:ℝ)^d = Real.exp ((d:ℝ)*Real.log (n:ℝ)) by
    rw [Real.exp_natCast_mul, Real.exp_log hn'], ← Real.exp_add, Real.exp_le_exp]
  linarith only [h]

theorem scaled_exp_box_decay (d s : ℕ) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (r c : ℝ) (hr : 0 < r) (hc : 0 < c) (hd : (d:ℝ)*r < c)
    (hb : ∀ᶠ n in atTop, u n * Real.log (n:ℝ) / (n:ℝ) ≤ r) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * Real.exp (-(c/u n)*(n:ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hneg : (d:ℝ) - c/r < 0 := sub_neg.mpr ((lt_div_iff₀ hr).mpr hd)
  have hlim := (Real.tendsto_exp_atBot.comp
    (ht.atTop_mul_const_of_neg hneg)).const_mul (boxVol d s)
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (boxVol_pos _ _).le
    (Real.exp_pos _).le) ?_ hlim
  filter_upwards [hp,hb,eventually_ge_atTop (1:ℕ)] with n hu h hn
  exact scaled_exp_box_le d s n hn (u n) r c hu hr hc h

theorem exp_box_decay (d s : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * Real.exp (-c*(n:ℝ))) atTop (𝓝 0) := by
  have ho : Tendsto (fun n : ℕ => 1 * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero, pow_one] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨r,hr,hd,hb⟩ := scale_margin d (fun _ => 1) ho c hc
  simpa only [div_one] using
    scaled_exp_box_decay d s (fun _ => 1) (.of_forall fun _ => zero_lt_one) r c hr hc hd hb

theorem floor_box_decay_of_margin (d s : ℕ) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (r : ℝ) (hr : 0 < r) (hd : (d:ℝ)*r < Real.log 2)
    (hb : ∀ᶠ n in atTop, u n * Real.log (n:ℝ) / (n:ℝ) ≤ r) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0) := by
  have hlim := (scaled_exp_box_decay d s u hp r (Real.log 2) hr
    (Real.log_pos (by norm_num)) hd hb).const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (boxVol_pos _ _).le
    (by positivity)) ?_ hlim
  filter_upwards [hp] with n hn
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (half_pow_floor (u n) hn n) (boxVol_pos _ _).le

theorem floor_box_decay (d s : ℕ) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (ho : Tendsto (fun n : ℕ => u n * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0) := by
  obtain ⟨r,hr,hd,hb⟩ := scale_margin d u ho (Real.log 2) (Real.log_pos (by norm_num))
  exact floor_box_decay_of_margin d s u hp r hr hd hb

end
end IsingStability.Stopped
