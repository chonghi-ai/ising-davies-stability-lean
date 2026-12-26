import Cov30DSS

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

def pair (i o : V) := E J S g (fun x => spinSign (x o) * spinSign (x i))

def covariance (i o : V) := pair J S g i o - mag J S g o * mag J S g i

theorem pin_pair (i o : V) (b : Bool) :
    pin J S g i b (fun x => spinSign (x o)*spinSign (x i)) =
      cond J S g i b o * spinSign b := by
  rw [← pin_single,pin,pin]
  simp only [Function.update_self,E,total,← mul_assoc,← Finset.sum_mul,mul_div_right_comm]

theorem cov_mix (r A B : ℝ) (hr : 0 < r) :
    mix r A (-B) - mix r A B * val r = (1-(val r)^2) * ((A-B)/2) := by
  unfold val mix
  field_simp
  ring

theorem val_sq (r : ℝ) (hr : 0 < r) : (val r)^2 ≤ 1 := by
  unfold val mix
  rw [div_pow,div_le_iff₀ (by positivity)]
  linarith

variable (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) {i : V} (hi : i ∈ S)
include hs hd hi

theorem cov_split (o : V) :
    covariance J S g i o = (1 - (mag J S g i)^2) *
      ((cond J S g i true o - cond J S g i false o)/2) := by
  rw [covariance,pair,E_split J S g hs hd hi,pin_pair,pin_pair,
    mag_one J S g hs hd hi o,mag_one J S g hs hd hi i,coord_self]
  simp only [coord,mul_one,spinSign,↓reduceIte,Bool.false_eq_true,mul_neg]
  exact cov_mix _ _ _ (odds_pos J S g i)

theorem mag_sq : (mag J S g i)^2 ≤ 1 := by
  rw [mag_one J S g hs hd hi i, coord_self, mul_one]
  exact val_sq _ (odds_pos J S g i)

omit hs hd hi in
theorem cond_zero (i o : V) : cond J S 0 i false o = -cond J S 0 i true o := by
  by_cases he : o = i
  · norm_num [cond,he,spinSign]
  simp only [cond,he,↓reduceIte,addSpin_true,addSpin_false,zero_add,zero_sub,mag_neg]

theorem pair_zero (o : V) : pair J S 0 i o = cond J S 0 i true o := by
  have h := cov_split J S 0 hs hd hi o
  rw [covariance,mag_zero,mag_zero,cond_zero] at h
  linarith

end
end IsingStability.Stopped.DSS
