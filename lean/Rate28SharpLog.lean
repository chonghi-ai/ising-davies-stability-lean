import Rate28Log

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L m : ℕ} {x : ℝ}

theorem log_extra (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    11/12*x ≤ Real.log (1+x+x^2/2) := by
  have h₀ : 0 < 1+x/6 := by positivity
  have h₁ : (1+x/6)^6 ≤ 1+x+x^2/2 := by
    let r (u : ℝ) := 15/36 + 20/216*u + 15/1296*u^2 + 6/7776*u^3 + u^4/46656
    have h₂ : r x ≤ r (1/2) := by unfold r; gcongr
    have h₃ : r (1/2) ≤ 1/2 := by norm_num [r]
    calc
      _ = 1+x+x^2*r x := by unfold r; ring
      _ ≤ 1+x+x^2*(1/2) := by gcongr; exact h₂.trans h₃
      _ = _ := by ring
  apply le_trans _ (Real.log_le_log (by positivity) h₁)
  rw [Real.log_pow,Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h₀) (by norm_num))
  field_simp
  nlinarith

theorem log_two : (3:ℝ)/5 ≤ Real.log 2 := by
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < (5/4)^3) (by norm_num : (5/4:ℝ)^3 ≤ 2)
  rw [Real.log_pow,Nat.cast_ofNat] at ht
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)]

theorem log_volume (hd : 1 ≤ d) (hl : 256 ≤ L)
    (hx : 0 ≤ x) (h : (1+x)^m ≤ 2*d*(L:ℝ)^d) :
    8*m*Real.log (1+x) ≤ 9*d*Real.log L := by
  have hd' : 2*(d:ℝ) ≤ 2^d := by exact_mod_cast two_dim d hd
  have hl' : (2:ℝ)^8 ≤ L := by norm_num; exact_mod_cast hl
  have hv : (2*(d:ℝ))^8 ≤ (L:ℝ)^d := by
    apply (pow_le_pow_left₀ (by positivity) hd' 8).trans
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl' d
  have hz : ((1+x)^m)^8 ≤ ((L:ℝ)^d)^9 := by
    apply (pow_le_pow_left₀ (by positivity) h 8).trans
    rw [mul_pow,show 9 = 8+1 from rfl,pow_succ _ 8,mul_comm _ ((L:ℝ)^d)]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  have ht := Real.log_le_log (by positivity) hz
  simp only [Real.log_pow,Nat.cast_ofNat] at ht
  linarith

theorem small_scale (hd : 2 ≤ d) (hl : 3 ≤ L) (hs : L ≤ 255) :
    (L:ℝ) ≤ 16*(d:ℝ)^2 * Real.log L := by
  have h₂ : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hc := log_two
  have ha := hc.trans (Real.log_le_log (by norm_num) h₂)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hf : 64 ≤ 16*(d:ℝ)^2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ Real.log L))
  by_cases h : 128 ≤ L
  · have hb : (2:ℝ)^7 ≤ L := by norm_num; exact_mod_cast h
    have he := Real.log_le_log (by positivity) hb
    rw [Real.log_pow,Nat.cast_ofNat] at he
    linarith [show (L:ℝ) ≤ 255 by exact_mod_cast hs]
  by_cases ht : 16 ≤ L
  · have hb : (2:ℝ)^4 ≤ L := by norm_num; exact_mod_cast ht
    have he := Real.log_le_log (by positivity) hb
    rw [Real.log_pow,Nat.cast_ofNat] at he
    linarith [show (L:ℝ) < 128 by exact_mod_cast Nat.lt_of_not_ge h]
  linarith [show (L:ℝ) < 16 by exact_mod_cast Nat.lt_of_not_ge ht]

end
end IsingStability.Stopped.Susc.Rate
