import Rate28Pair
import Rate28Log
import Rate28Cone

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
variable {i j : TorusSite d L} {m : ℕ}

include hl
theorem filter_eval (h : 6*m < torusDepth i j) :
    Local (near i (6*m)) (U J β (scan d L) (obs i) m) ∧
    ip J β (U J β (scan d L) (obs i) m) (obs j) =
      T (2/rho d L J β-1) m * corr J β i j := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [T,one_mul]
    exact ⟨near_obs i,ip_obs J β i j⟩
  | one =>
    rw [U_start,T,← ip_obs]
    exact affine_layer hl J β (n := 0) h (near_obs i)
  | more k h₀ h₁ =>
    obtain ⟨ha,ea⟩ := h₀ (by omega)
    obtain ⟨hb,eb⟩ := h₁ (by omega)
    have hi : 6*(k+1)+6 < torusDepth i j := by omega
    obtain ⟨hc,ec⟩ := affine_layer hl J β hi hb
    rw [U_rec,show 6*(k+2) = 6*(k+1)+6 by omega]
    refine ⟨hc.smul_sub (ha.mono fun s hs => by unfold near at hs ⊢; omega) _,?_⟩
    rw [ip_left_sub, ip_left_smul,ec,eb,ea,T]
    ring

theorem filter_bound (hd : 1 ≤ d) (h : 6*m < torusDepth i j) :
    T (2/rho d L J β-1) m * corr J β i j ≤ 1 := by
  rw [← (filter_eval hl J β h).2]
  have hb := pair_bound hl hd (scan_complete d L) (obs_centered J β i) m
  have hc := ip_cauchy J β (U J β (scan d L) (obs i) m) (obs j)
  rw [obs_unit] at hc hb
  nlinarith only [hc,hb]

theorem cor_decay (hd : 1 ≤ d) (h : 6*m < torusDepth i j) (hc : 0 ≤ corr J β i j) :
    (1 + Real.sqrt (mswSpectralGap d L (β*J))/d)^m * corr J β i j ≤ 2 := by
  have ht := T_grow (by positivity) (amplification hd hl J β) m
  linarith only [mul_le_mul_of_nonneg_right ht hc, filter_bound hl J β hd h]

theorem power_test (hd : 1 ≤ d) (h : 6*m < torusDepth i j)
    (hc : 1 ≤ d * (L:ℝ)^d * corr J β i j) :
    (1 + Real.sqrt (mswSpectralGap d L (β*J))/d)^m ≤ 2*d*(L:ℝ)^d := by
  have hp : 0 ≤ corr J β i j :=
    (pos_of_mul_pos_right (zero_lt_one.trans_le hc) (by positivity)).le
  have hu := cor_decay hl J β hd h hp
  have hs := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (1 + Real.sqrt (mswSpectralGap d L (β*J))/d)^m by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ d * (L:ℝ)^d)]

end
end IsingStability.Stopped.Susc.Rate
