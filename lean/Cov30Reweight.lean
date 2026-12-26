import Cov30Tilt

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Wing
variable {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
  (b : ℝ) (g : V → ℝ) (z : Spin V) (i : V) {q : ℝ}

theorem law_pos (x : Spin V) : 0 < bdLaw M b g x :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem law_sum : ∑ x, bdLaw M b g x = 1 := by
  unfold bdLaw bdNormalize
  rw [← Finset.sum_div, div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))]

def bump (q : ℝ) (k : V) := g k + if i = k then Real.log q / 2 * spinSign (z i) else 0

theorem bump_exp (hq : 0 < q) (x : Spin V) :
    Real.exp (bdExponent M b (bump g z i q) x) =
      Real.exp (bdExponent M b g x) * (Real.exp (-(Real.log q / 2)) * (1+(q-1)*hit z i x)) := by
  have hv : bdExponent M b (bump g z i q) x =
      bdExponent M b g x + Real.log q / 2 * spinSign (z i) * spinSign (x i) := by
    unfold bdExponent
    simp [bump,dotProduct,add_mul,ite_mul,Finset.sum_add_distrib,add_assoc]
  rw [hv,Real.exp_add]
  congr 1
  have hz : Real.exp (Real.log q / 2) = Real.exp (-(Real.log q / 2)) * q := by
    conv_rhs => arg 2; rw [← Real.exp_log hq]
    rw [← Real.exp_add]
    congr 1
    ring
  cases e : x i <;> cases f : z i <;> simp [hit,spinSign,e,f,hz]

theorem reweight (hq : 0 < q) :
    ∃ D : ℝ, 0 < D ∧ D = 1+(q-1)*one (bdLaw M b g) z i ∧
      ∀ x, D * bdLaw M b (bump g z i q) x = bdLaw M b g x * (1+(q-1)*hit z i x) := by
  let Z (f : V → ℝ) := ∑ y, Real.exp (bdExponent M b f y)
  have hZ (f : V → ℝ) : 0 < Z f :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let D := Z (bump g z i q) / (Z g * Real.exp (-(Real.log q / 2)))
  have hh (x : Spin V) :
      D * bdLaw M b (bump g z i q) x = bdLaw M b g x * (1+(q-1)*hit z i x) := by
    change D * (Real.exp _ / Z (bump g z i q)) = (Real.exp _ / Z g) * _
    rw [bump_exp M b g z i hq]
    dsimp only [D]
    have := hZ g
    have := hZ (bump g z i q)
    field_simp
  refine ⟨D,div_pos (hZ _) (mul_pos (hZ _) (Real.exp_pos _)),?_,hh⟩
  have he (x : Spin V) : D * bdLaw M b (bump g z i q) x =
      bdLaw M b g x + (q-1)*(bdLaw M b g x * hit z i x) := by rw [hh];ring
  have hh' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => he x)
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,law_sum,law_sum,mul_one] at hh'

end
end IsingStability.Stopped.DSS
