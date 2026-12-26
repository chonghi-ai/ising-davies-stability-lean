import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Comparison along arbitrarily large torus sides

A good side b is reused at the largest admissible integer time
n = (b - 3) / (2s). The strict gap above 2sr absorbs the bounded
rounding error. No divisibility or congruence condition on b is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter
noncomputable section

theorem frequent_side_scale (s : ℕ) (hs : 0 < s) (u : ℕ → ℝ)
    (hp : ∀ᶠ b in atTop, 0 < u b) (r w : ℝ) (hr : 0 < r) (hw : 2 * (s:ℝ) * r < w)
    (hf : ∃ᶠ b : ℕ in atTop, u b * Real.log (b:ℝ) / (b:ℝ) ≤ r) :
    ∃ᶠ n : ℕ in atTop, ∃ b : ℕ, 2*s*n+3 ≤ b ∧ 0 < u b ∧
      u b * Real.log (n:ℝ) / (n:ℝ) ≤ w := by
  have hgap := sub_pos.mpr hw
  obtain ⟨k,hk⟩ := exists_nat_ge ((2*(s:ℝ)+3)*r / (w-2*s*r))
  refine frequently_atTop.mpr fun N => ?_
  let m := max (max k N) 1
  obtain ⟨b,hb,hb',hu⟩ := frequently_atTop.mp (hf.and_eventually hp) (m*(2*s)+3)
  have hs' : 0 < 2*s := by omega
  let n := (b-3)/(2*s)
  have hm : m ≤ n := (Nat.le_div_iff_mul_le hs').mpr (by omega)
  have hk' : k ≤ n := le_trans ((le_max_left k N).trans (le_max_left _ _)) hm
  have hN : N ≤ n := le_trans ((le_max_right k N).trans (le_max_left _ _)) hm
  have hn : 0 < n := le_trans (le_max_right (max k N) 1) hm
  have hlo : 2*s*n+3 ≤ b := by
    have h : 2*s*n ≤ b-3 := Nat.mul_div_le _ _
    omega
  have hhi : b ≤ 2*s*n + (2*s+3) := by
    have h : b-3 < 2*s*(n+1) := Nat.lt_mul_div_succ _ hs'
    rw [mul_add, mul_one] at h
    omega
  refine ⟨n,hN,b,hlo,hu,?_⟩
  have hnb : n ≤ b := le_trans (Nat.div_le_self _ _) (Nat.sub_le b 3)
  have hn' : 0 < (n:ℝ) := by positivity
  have hb'' : 0 < (b:ℝ) := hn'.trans_le (Nat.cast_le.mpr hnb)
  have hc : (2*(s:ℝ)+3)*r ≤ (n:ℝ)*(w-2*s*r) :=
    (div_le_iff₀ hgap).mp (hk.trans (Nat.cast_le.mpr hk'))
  apply (div_le_iff₀ hn').mpr
  calc
    _ ≤ u b * Real.log (b:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hn' (Nat.cast_le.mpr hnb)) hu.le
    _ ≤ r * (b:ℝ) := (div_le_iff₀ hb'').mp hb'
    _ ≤ r * (2*(s:ℝ)*n + (2*s+3)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hr.le
    _ ≤ w * n := by linarith only [hc]

end
end IsingStability.Stopped
