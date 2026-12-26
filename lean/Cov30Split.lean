import Cov30Mix
import Cov30Erase

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

def pin (i : V) (b : Bool) (F : Spin V → ℝ) :=
  E J (S.erase i) (addSpin J g i b) (fun x => F (Function.update x i b))

def mass (i : V) (b : Bool) :=
  Real.exp (g i * spinSign b) * Z J (S.erase i) (addSpin J g i b)

def odds (i : V) := mass J S g i true / mass J S g i false

theorem mass_pos (i : V) (b : Bool) : 0 < mass J S g i b :=
  mul_pos (Real.exp_pos _) (Z_pos _ _ _)

theorem odds_pos (i : V) : 0 < odds J S g i :=
  div_pos (mass_pos _ _ _ _ _) (mass_pos _ _ _ _ _)

theorem E_const (c : ℝ) : E J S g (fun _ => c) = c := by
  rw [E,total,← Finset.sum_mul]
  change Z J S g * c / Z J S g = c
  rw [mul_comm,mul_div_cancel_right₀ _ (Z_pos _ _ _).ne']

theorem sum_update (i : V) (F : Spin V → ℝ) :
    2 * ∑ x, F x = (∑ x, F (Function.update x i true)) + ∑ x, F (Function.update x i false) := by
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← (fullFlip i).sum_comp F]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change F x + F (Function.update x i (!(x i))) = _
  have hx := Function.update_eq_self i x
  cases h : x i <;> rw [h] at hx <;> simp [hx,add_comm]

variable (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) {i : V} (hi : i ∈ S)
include hs hd hi

theorem total_pinned (F : Spin V → ℝ) :
    2 * total J S g F =
    mass J S g i true * pin J S g i true F + mass J S g i false * pin J S g i false F := by
  have ht (b : Bool) : (∑ x, Real.exp (energy J S g (Function.update x i b)) *
      F (Function.update x i b)) = mass J S g i b * pin J S g i b F := by
    simp_rw [energy_pin J S g hs hd hi,Real.exp_add,mul_assoc,← Finset.mul_sum]
    rw [mass,pin,E,mul_assoc,mul_div_cancel₀ _ (Z_pos _ _ _).ne']
    rfl
  rw [total,sum_update i,ht,ht]

theorem E_split (F : Spin V → ℝ) :
    E J S g F = mix (odds J S g i) (pin J S g i true F) (pin J S g i false F) := by
  have he := total_pinned J S g hs hd hi (fun _ => 1)
  simp only [total,mul_one,pin,E_const] at he
  change 2 * Z J S g = _ at he
  rw [E,← mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),he,total_pinned J S g hs hd hi]
  have hp := mass_pos J S g i true
  have hm := mass_pos J S g i false
  unfold mix odds
  field_simp
  ring

end
end IsingStability.Stopped.DSS
