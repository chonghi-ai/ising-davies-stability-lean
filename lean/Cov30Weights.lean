import BD29Rows
import SuscGriffiths

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

def energy (x : Spin V) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, J i j * spinSign (x i) * spinSign (x j)) / 2 +
    ∑ i ∈ S, g i * spinSign (x i)

def total (F : Spin V → ℝ) := ∑ x, Real.exp (energy J S g x) * F x
def Z := ∑ x, Real.exp (energy J S g x)
def E (F : Spin V → ℝ) := total J S g F / Z J S g
def mag (o : V) := E J S g (fun x => spinSign (x o))

theorem Z_pos : 0 < Z J S g :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem law_E (F : Spin V → ℝ) :
    E J S g F = ∑ x, bdNormalize (energy J S g) x * F x := by
  simp only [E,Z,total,bdNormalize,div_mul_eq_mul_div,← Finset.sum_div]

omit [Fintype V] [DecidableEq V] in
theorem energy_neg (x : Spin V) :
    energy J S (-g) (Susc.turn (fun _ => false) x) = energy J S g x := by
  have he (i : V) : spinSign (Susc.turn (fun _ => false) x i) = -spinSign (x i) := by
    cases h : x i <;> simp [Susc.turn,h,spinSign]
  simp only [energy,Pi.neg_apply,he,mul_neg,neg_mul,neg_neg]

theorem mag_neg (o : V) : mag J S (-g) o = -mag J S g o := by
  let f := Susc.turn (fun _ : V => false)
  have he (x : Spin V) : spinSign (f x o) = -spinSign (x o) := by
    cases h : x o <;> simp [f,Susc.turn,h,spinSign]
  unfold mag E Z total
  rw [← Equiv.sum_comp f (fun x => Real.exp (energy J S (-g) x) * spinSign (x o)),
    ← Equiv.sum_comp f (fun x => Real.exp (energy J S (-g) x))]
  simp only [he,f,energy_neg,mul_neg,Finset.sum_neg_distrib,neg_div]

end
end IsingStability.Stopped.DSS
