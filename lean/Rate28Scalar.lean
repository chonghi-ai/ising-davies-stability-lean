import Rate28Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

def T (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | k+2 => 2*a*T a (k+1) - T a k

theorem T_exact (a b : ℝ) (h : b^2 = a^2 - 1) (m : ℕ) :
    T a m = ((a+b)^m + (a-b)^m)/2 := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [T]
  | one => rw [T]; ring
  | more k h₀ h₁ =>
    rw [T, h₀, h₁, pow_succ _ (k+1), pow_succ _ (k+1), pow_succ, pow_succ]
    linear_combination -((a+b)^k + (a-b)^k)/2 * h

theorem T_grow {a x : ℝ} (hx : 0 ≤ x) (ha : a = 1+x^2/2) (m : ℕ) :
    (1+x)^m ≤ 2*T a m := by
  have ha1 : 1 ≤ a := by nlinarith
  have hs : x^2 ≤ a^2-1 := by nlinarith [sq_nonneg (a-1)]
  let b := Real.sqrt (a^2-1)
  have hb : b^2 = a^2-1 := Real.sq_sqrt ((sq_nonneg x).trans hs)
  have hn : 0 ≤ b := Real.sqrt_nonneg _
  have hl : x ≤ b := by nlinarith
  have hu : b ≤ a := by nlinarith
  rw [T_exact a b hb]
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1+x) (by linarith : 1+x ≤ a+b) m,
    pow_nonneg (sub_nonneg.mpr hu) m]

theorem rounded {L : ℕ} (hl : 32 ≤ L) :
    let r := (L-1)/2-1
    2*(r+1)+1 ≤ L ∧ 6*(r/6) < r+1 ∧ L ≤ 24*(r/6) := by
  dsimp
  omega

theorem two_dim (d : ℕ) (hd : 1 ≤ d) : 2*d ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

end
end IsingStability.Stopped.Susc.Rate
