import Minus31Law

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {V : Type} [DecidableEq V]
def setIn (S : Finset V) (x y : Spin V) : Spin V :=
  fun i => if i ∈ S then y i else x i

def resample (S : Finset V) : Spin V × Spin V ≃ Spin V × Spin V :=
  Equiv.ofBijective (fun z => (setIn S z.1 z.2,setIn S z.2 z.1))
    (Function.Involutive.bijective (by intro z; ext i <;> by_cases h : i ∈ S <;> simp [setIn,h]))

variable [Fintype V]

def avg (A : Spin V → ℝ) (x : Spin V) := Real.exp (A x)

theorem sample (S : Finset V) (A w f : Spin V → ℝ)
    (hw : ∀ x y, w (setIn S x y) = w x)
    (ha : ∀ x y, A (setIn S x y) + A (setIn S y x) = A x + A y)
    (hf : ∀ x y, f (setIn S x y) = f y) :
    (∑ x, f x * (w x * avg A x)) = mean A f * ∑ x, w x * avg A x := by
  rw [mean,div_mul_eq_mul_div,eq_div_iff (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)),
    mul_comm _ (∑ x, w x * avg A x),Finset.sum_mul_sum,Finset.sum_mul_sum,
    ← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (resample S)
  rintro ⟨x,y⟩
  simp only [resample,Equiv.ofBijective_apply,hw,hf,avg]
  have he := congrArg Real.exp (ha x y)
  rw [Real.exp_add,Real.exp_add] at he
  linear_combination -(w x * f x) * he

end
end IsingStability.Stopped.Susc.Free.SL.Minus

