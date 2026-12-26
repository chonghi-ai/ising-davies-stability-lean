import Rate28SharpLog
import Rate28Time

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free Free.SL
variable {d L m : ℕ} {J β x a : ℝ}

theorem extra_growth (hx : 0 ≤ x) (ha : a = 1+x^2/2) (m : ℕ) :
    (1+x+x^2/2)^m ≤ 2*T a m := by
  have ha1 : 1 ≤ a := by nlinarith
  have hs : x^2 ≤ a^2-1 := by nlinarith [sq_nonneg (a-1)]
  let b := Real.sqrt (a^2-1)
  have hb : b^2 = a^2-1 := Real.sq_sqrt ((sq_nonneg x).trans hs)
  have hn : 0 ≤ b := Real.sqrt_nonneg _
  have hl : x ≤ b := by nlinarith
  have hu : b ≤ a := by nlinarith
  rw [T_exact a b hb]
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+x+x^2/2)
    (by linarith : 1+x+x^2/2 ≤ a+b) m, pow_nonneg (sub_nonneg.mpr hu) m]

theorem extra_power (hd : 1 ≤ d) (hl : 3 ≤ L) {i j : TorusSite d L} (h : 6*m < torusDepth i j)
    (hc : 1 ≤ d * (L:ℝ)^d * corr J β i j) :
    let z := Real.sqrt (mswSpectralGap d L (β*J))/d
    (1+z+z^2/2)^m ≤ 2*d*(L:ℝ)^d := by
  have hp : 0 ≤ corr J β i j :=
    (pos_of_mul_pos_right (zero_lt_one.trans_le hc) (by positivity)).le
  have ht := extra_growth (by positivity) (amplification hd hl J β) m
  have hv := mul_le_mul_of_nonneg_right ht hp
  let z := Real.sqrt (mswSpectralGap d L (β*J))/d
  have hu : (1+z+z^2/2)^m * corr J β i j ≤ 2 := by
    unfold z
    linarith only [hv, filter_bound hl J β hd h]
  have hs := mul_le_mul_of_nonneg_left hc (show 0 ≤ (1+z+z^2/2)^m by unfold z; positivity)
  dsimp only
  unfold z at hs hu
  linarith only [hs,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ d * (L:ℝ)^d)]

theorem sharp_log (hd : 2 ≤ d) (hl : 256 ≤ L) (hm : L ≤ 13*m)
    (hx : 0 ≤ x) (hu : x ≤ 1/2) (h : (1+x+x^2/2)^m ≤ 2*d*(L:ℝ)^d) :
    x * L ≤ 16*d*Real.log L := by
  rw [add_assoc] at h
  have ht := log_volume (by omega : 1 ≤ d) hl (by positivity) h
  rw [← add_assoc] at ht
  have hm' : (L:ℝ) ≤ 13*m := by exact_mod_cast hm
  have hs := mul_le_mul_of_nonneg_left (log_extra hx hu) (Nat.cast_nonneg m)
  linarith only [ht, hs,mul_le_mul_of_nonneg_left hm' hx,mul_nonneg hx (Nat.cast_nonneg m)]

end
end IsingStability.Stopped.Susc.Rate
