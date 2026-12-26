import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Odd-width slabs defeat every power prefactor with exponential decay -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

/-- The half-length is n + 1, the active dimension is d, and the ambient dimension is d + 1. -/
def thinTime (d n : ℕ) : ℝ := ((n:ℝ)+1)/(16*((d:ℝ)+1))

theorem thinTime_pos (d n : ℕ) : 0 < thinTime d n := by
  unfold thinTime
  positivity

theorem thinTime_width (d n : ℕ) :
    thinTime d n = (((2*n+1 : ℕ):ℝ)+1)/(32*((d:ℝ)+1)) := by
  unfold thinTime
  push_cast
  field_simp
  ring

theorem thin_volume_limit (d : ℕ) (V : ℕ → ℕ)
    (hv : ∀ n, 1 ≤ n → V n ≤ 3*(2*n+3)^d) (C ζ γ : ℝ)
    (hc : 0 < C) (hz : 0 ≤ ζ) (hg : 0 < γ) :
    Tendsto (fun n => C * (V n : ℝ)^ζ * Real.exp (-γ * thinTime d n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  let b := γ / (16*((d:ℝ)+1))
  have hb : 0 < b := by unfold b; positivity
  have hu := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d:ℝ)*ζ) b hb).comp hn).const_mul
    (C * (3 * (3:ℝ)^d)^ζ)
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with n h
  have h1 : (V n : ℝ) ≤ 3 * (3:ℝ)^d * ((n:ℝ)+1)^d := by
    rw [mul_assoc, ← mul_pow]
    exact_mod_cast (hv n h).trans (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_left (show 2*n+3 ≤ 3*(n+1) by omega) d))
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hz
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)] at h2
  simp only [Function.comp_apply]
  rw [show -γ * thinTime d n = -b * ((n:ℝ)+1) from by unfold b thinTime; ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc.le)
    (Real.exp_pos _).le).trans_eq ?_
  ring

theorem thin_no_exp (d : ℕ) (m : ℝ) (hm : 0 < m) (V : ℕ → ℕ) (D : ℕ → ℝ → ℝ)
    (hv : ∀ n, 1 ≤ n → V n ≤ 3*(2*n+3)^d)
    (hl : ∀ n, 1 ≤ n → 2*m-(1/2:ℝ)^n ≤ D n (thinTime d n)) :
    ¬ ∃ C ζ γ : ℝ, 0 < C ∧ 0 ≤ ζ ∧ 0 < γ ∧ ∀ n, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      D n t ≤ C * (V n : ℝ)^ζ * Real.exp (-γ*t) := by
  rintro ⟨C,ζ,γ,hc,hz,hg,hb⟩
  have he := (thin_volume_limit d V hv C ζ γ hc hz hg).eventually_lt_const hm
  have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const hm
  obtain ⟨n,hn,h1,h2⟩ := ((eventually_ge_atTop 1).and (he.and hq)).exists
  exact (not_lt_of_ge (show m ≤ 2*m-(1/2:ℝ)^n by linarith only [h2]))
    (((hl n hn).trans (hb n hn _ (thinTime_pos d n).le)).trans_lt h1)

end
end IsingStability.Stopped
