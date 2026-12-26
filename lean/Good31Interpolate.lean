import Good31Static
import Plus31Mono

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

open Filter Topology Susc.Free
variable {d N r : ℕ} {K h c : ℝ}

theorem bracket_radius (r : ℕ) (hr : 4 ≤ r) :
    4*(r/4).sqrt^2 ≤ r ∧ 2*r+1 ≤ 32*(r/4).sqrt^2 := by
  have h1 := Nat.sqrt_le (r/4)
  have h2 := Nat.lt_succ_sqrt (r/4)
  have h3 := Nat.sqrt_pos.mpr (by omega : 0 < r/4)
  have ha : ((r/4).sqrt+1)^2 ≤ 4*(r/4).sqrt^2 := by
    nlinarith [Nat.mul_le_mul_left (r/4).sqrt h3]
  rw [sq] at ha
  simp only [sq,Nat.succ_eq_add_one] at *
  omega

theorem interpolate (hK : 0 ≤ K) (hc : 0 < c)
    (hf : ∀ᶠ n : ℕ in atTop, cubeSpread d K h 1 (4*n^2) ≤ 2 * Real.exp (-(c/2)*(n:ℝ)^2)) :
    ∀ᶠ r : ℕ in atTop, cubeSpread d K h 1 r ≤
      2 * Real.exp (-(c/64)*(2*(r:ℝ)+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (4*N^2),eventually_ge_atTop (4:ℕ)] with r hr hr'
  let n := (r/4).sqrt
  have hn : N ≤ n := Nat.le_sqrt.mpr (by rw [← sq];omega)
  obtain ⟨ha,hb⟩ := bracket_radius r hr'
  refine (Light.spread_mono d ha hK h).trans ((hN n hn).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hz : 2*(r:ℝ)+1 ≤ 32*(n:ℝ)^2 := by exact_mod_cast hb
  linarith [mul_le_mul_of_nonneg_left hz hc.le]

end
end IsingStability.Stopped.Good
