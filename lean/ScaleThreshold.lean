import ScaleDecay

/-!
# Exact decay threshold for the majorant in (5.6)

The equivalence concerns the scalar majorant alone. No lower bound
for the physical distance between states is inferred.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem floor_box_sandwich (d s n : ℕ) (hs : 1 ≤ s) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) :
    let w := Real.exp (-(Real.log 2 * (n:ℝ) / t - (d:ℝ) * Real.log (n:ℝ)))
    let b := boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/t⌋₊
    w ≤ b ∧ b ≤ (2*boxVol d s)*w := by
  intro w b
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : w = (n:ℝ)^d * Real.exp (-(Real.log 2/t)*(n:ℝ)) := by
    unfold w
    rw [show -(Real.log 2 * (n:ℝ) / t - (d:ℝ) * Real.log (n:ℝ)) =
      (d:ℝ)*Real.log (n:ℝ) + (-(Real.log 2/t))*(n:ℝ) by ring]
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hn']
  have hv : (n:ℝ)^d ≤ boxVol d (s*n) := by
    have h : n ≤ 2 * (s*n) + 1 := by have := Nat.le_mul_of_pos_left n hs; omega
    unfold boxVol
    exact_mod_cast Nat.pow_le_pow_left h d
  rw [he]
  constructor
  · refine mul_le_mul hv ?_ (Real.exp_pos _).le (boxVol_pos _ _).le
    rw [half_pow_exp, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hn'.le ht.le))
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    calc
      _ = -((n:ℝ)/t * Real.log 2) := by ring
      _ ≤ _ := (neg_le_neg h).trans_eq (by ring)
  · exact (mul_le_mul (linear_box_bound d s n hn) (half_pow_floor t ht n)
      (by positivity) (mul_nonneg (boxVol_pos d s).le (by positivity))).trans_eq (by ring)

theorem floor_box_decay_iff (d s : ℕ) (hs : 1 ≤ s) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => Real.log 2 * (n:ℝ) / u n - (d:ℝ) * Real.log (n:ℝ)) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hp, eventually_ge_atTop (1:ℕ), h.eventually (gt_mem_nhds (Real.exp_pos (-b)))]
      with n hn hn' hb
    exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp
      ((floor_box_sandwich d s n hs hn' _ hn).1.trans_lt hb))).le
  · intro h
    have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (2 * boxVol d s)
    rw [mul_zero] at ht
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (boxVol_pos _ _).le
      (by positivity)) ?_ ht
    filter_upwards [hp, eventually_ge_atTop (1:ℕ)] with n hn hn'
    exact (floor_box_sandwich d s n hs hn' _ hn).2

theorem gap_eventually_le (d : ℕ) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (hgap : Tendsto (fun n : ℕ => Real.log 2 * (n:ℝ) / u n -
      (d:ℝ) * Real.log (n:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, u n ≤ (n:ℝ) := by
  filter_upwards [hp, eventually_ge_atTop (1:ℕ), hgap.eventually_ge_atTop (Real.log 2)]
    with n hu hn hb
  have hl : 0 ≤ (d:ℝ) * Real.log (n:ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  have hv := hb.trans (sub_le_self _ hl)
  exact (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    ((le_div_iff₀ hu).mp hv)

/-- The leading coefficient log(2)/d gives a nonvanishing majorant at exact equality. -/
def endpointTime (d n : ℕ) : ℝ := Real.log 2 * (n:ℝ) / ((d:ℝ) * Real.log (n:ℝ))

theorem endpoint_box_lower (d s n : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) (hn : 2 ≤ n) :
    0 < endpointTime d n ∧
    endpointTime d n * Real.log (n:ℝ) / (n:ℝ) = Real.log 2 / (d:ℝ) ∧
    1 ≤ boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/endpointTime d n⌋₊ := by
  have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hn' := zero_lt_one.trans h1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hl := Real.log_pos h1
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : 0 < endpointTime d n := div_pos (mul_pos hc hn') (mul_pos hd' hl)
  refine ⟨he,?_,?_⟩
  · unfold endpointTime
    field_simp
  · have hb := (floor_box_sandwich d s n hs (by omega) _ he).1
    have h : Real.log 2 * (n:ℝ) / endpointTime d n = (d:ℝ) * Real.log (n:ℝ) := by
      exact div_div_cancel₀ (mul_pos hc hn').ne'
    simpa only [h, sub_self, neg_zero, Real.exp_zero] using hb

theorem endpoint_box_not_decay (d s : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    ¬ Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/endpointTime d n⌋₊)
        atTop (𝓝 0) := by
  intro h
  have hi : (1:ℝ) ≤ 0 := ge_of_tendsto h
    ((eventually_ge_atTop (2:ℕ)).mono fun n hn => (endpoint_box_lower d s n hd hs hn).2.2)
  exact one_ne_zero (le_antisymm hi zero_le_one)

end
end IsingStability.Stopped
