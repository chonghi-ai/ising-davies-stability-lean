import Good31Static
import Ghost27Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

open Filter Topology Susc Susc.Free Susc.Free.SL
variable {d N R : ℕ} {h c : ℝ}

theorem vol_one (d r : ℕ) : 1 ≤ volume d r :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r] : (1:ℝ) ≤ 2*r+3)

theorem vol_mono (d : ℕ) {r s : ℕ} (he : r ≤ s) : volume d r ≤ volume d s := by
  unfold volume
  gcongr

theorem grid_le (d r : ℕ) : ((cube d r).card:ℝ) ≤ volume d r := by
  rw [cube,grid_card]
  unfold volume
  push_cast
  gcongr
  norm_num

theorem size_v (d R : ℕ) : (Fintype.card (Susc.Free.SL.Vertex d R):ℝ) + 1 ≤ 3 * volume d R := by
  simp only [Susc.Free.SL.Vertex,Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one]
  linarith [vol_one d R,grid_le d R]

theorem size_l (d R : ℕ) :
    (Fintype.card (Susc.Free.SL.Label d R):ℝ) + 1 ≤ (2*d+1:ℝ)*volume d R := by
  simp only [Susc.Free.SL.Label,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_ofNat]
  linarith [vol_one d R,mul_le_mul_of_nonneg_left (grid_le d R) (Nat.cast_nonneg (α := ℝ) d)]

theorem eventual_volume (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * volume d (4*n^2) < Real.exp (c*n) := by
  have ht := (Real.summable_pow_mul_exp_neg_nat_mul (2*d) hc).tendsto_atTop_zero
  have hlim := ht.const_mul (C*11^d)
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (1:ℕ),hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have hn1 : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have hvol : volume d (4*n^2) ≤ (11*(n:ℝ)^2)^d := by
    unfold volume
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul_of_nonneg_left hvol hC).trans_lt ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  rw [neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul] at hh
  exact hh

theorem vertex_guard (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fintype.card (Susc.Free.SL.Vertex d (4*n^2)) < 2^n := by
  filter_upwards [eventual_volume d (by norm_num : (0:ℝ) ≤ 3)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))] with n hn
  rw [mul_comm (Real.log 2),Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hn
  have hh := (size_v d (4*n^2)).trans_lt hn
  exact_mod_cast (show (Fintype.card (Susc.Free.SL.Vertex d (4*n^2)):ℝ) < 2^n by linarith)

theorem price_guard (d : ℕ) (u : ℝ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, 2*(d:ℝ)*Real.log (max 1 u *
      (Fintype.card (Susc.Free.SL.Label d (4*n^2)) + (1:ℝ))) ≤ h*n := by
  have ha : 0 < max (1:ℝ) u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [eventual_volume d (mul_nonneg ha.le (by positivity : (0:ℝ) ≤ 2*d+1))
    (div_pos hh (by positivity : (0:ℝ) < 2*d+1))] with n hn
  rw [mul_assoc] at hn
  have hc := (mul_le_mul_of_nonneg_left (size_l d (4*n^2)) ha.le).trans_lt hn
  have he := (Real.log_lt_iff_lt_exp (by positivity)).mpr hc
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at he
  have hu := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left 1 u)
    (by simp; positivity : (1:ℝ) ≤ (Fintype.card (Susc.Free.SL.Label d (4*n^2)):ℝ)+1))
  linarith

end
end IsingStability.Stopped.Good
