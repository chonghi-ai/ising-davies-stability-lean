import Theorem52

/-!
# Slack from the core volume

For a box of radius R, the core side length is exactly 2R−3.
A fixed positive increase of this side in the hypothesis supplies enough
slack to absorb the error in using a single torus of side 2R+3.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem thermo_core_volume {d R : ℕ} (hd : 0 < d) (hR : 4 ≤ R)
    (x : ℝ) (hx : 2*(R:ℝ)-3 ≤ x) :
    x * boxVol d (R-2) ≤ (2*(R:ℝ)-3) * x^d := by
  have hr : 4 ≤ (R:ℝ) := by exact_mod_cast hR
  have hy : 0 ≤ 2*(R:ℝ)-3 := by linarith
  have hex : ((2*(R-2)+1:ℕ):ℝ) = 2*(R:ℝ)-3 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ R)]
    norm_num
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [boxVol, Nat.cast_pow, hex, pow_succ, pow_succ]
  calc
    _ = (2*(R:ℝ)-3) * ((2*(R:ℝ)-3)^k * x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hx _) (hy.trans hx)) hy

theorem thermo_box_succ (d R : ℕ) :
    boxVol (d+1) R = (2*(R:ℝ)+1)*boxVol d R := by
  unfold boxVol
  rw [pow_succ', Nat.cast_mul]
  norm_cast

theorem thermo_core_slack {d R : ℕ} (hd : 0 < d) (hR : 4 ≤ R)
    (a u T : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hu : 0 ≤ u)
    (hs : 4*(2*(R:ℝ)-3+a)^d*u ≤ 1)
    (he : boxVol (d+1) R * Real.exp (-T) ≤ a/8) :
    boxVol d (R-2)*u + 2*(boxVol d R*Real.exp (-T)) ≤ 1/4 := by
  have hr : 4 ≤ (R:ℝ) := by exact_mod_cast hR
  let x := 2*(R:ℝ)-3+a
  have hx : 0 < x := by unfold x; linarith
  have hv := thermo_core_volume hd hR x (by unfold x; linarith)
  have hs' : 4*x*(boxVol d (R-2)*u) ≤ 2*(R:ℝ)-3 := by
    have h₁ := mul_le_mul_of_nonneg_right hv hu
    have h₂ := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 2*(R:ℝ)-3)
    unfold x at *
    linarith only [h₁,h₂]
  have he' : x*(boxVol d R*Real.exp (-T)) ≤ a/8 := by
    rw [thermo_box_succ, mul_assoc] at he
    exact (mul_le_mul_of_nonneg_right (show x ≤ 2*(R:ℝ)+1 by unfold x; linarith)
      (mul_nonneg (boxVol_pos d R).le (Real.exp_pos _).le)).trans he
  apply (mul_le_mul_iff_right₀ hx).mp
  unfold x at *
  linarith only [hs',he']

theorem thermo_max_test {d R : ℕ} (hd : 0 < d) (hR : 4 ≤ R)
    (a u v T α : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hu : 0 ≤ u)
    (hv : v ≤ u + Real.exp (-T))
    (hs : 4*(2*(R:ℝ)-3+a)^d*u ≤ 1)
    (he : boxVol (d+1) R * Real.exp (-T) ≤ a/8)
    (hz : boxVol d R * Real.exp (-α*T) ≤ 1/16) :
    max (boxVol d (R-2)*v) ((boxVol d R+1)*Real.exp (-α*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4 := by
  have hbase := thermo_core_slack hd hR a u T ha ha' hu hs he
  rw [← max_add_add_right]
  apply max_le
  · have h₁ := mul_le_mul_of_nonneg_left hv (boxVol_pos d (R-2)).le
    have h₂ := mul_le_mul_of_nonneg_right (boxVol_mono d (Nat.sub_le R 2))
      (Real.exp_pos (-T)).le
    linarith only [hbase,h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_right (boxVol_one_le d R) (Real.exp_pos (-α*T)).le
    have h₂ := mul_nonneg (boxVol_pos d (R-2)).le hu
    linarith only [hbase,h₁,h₂,hz]

theorem thermo_errors (d s : ℕ) (a α : ℝ) (ha : 0 < a) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, boxVol (d+1) (s*n) * Real.exp (-(n:ℝ)) ≤ a/8 ∧
      boxVol d (s*n) * Real.exp (-α*n) ≤ 1/16 := by
  have he := (exp_box_decay (d+1) s 1 zero_lt_one).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < a/8))
  have hz := (exp_box_decay d s α hα).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  filter_upwards [he,hz] with n he' hz'
  exact ⟨by simpa using he'.le,hz'.le⟩

end
end IsingStability.Stopped
