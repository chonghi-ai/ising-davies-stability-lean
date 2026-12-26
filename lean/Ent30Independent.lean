import Ent30Swap

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

open Wing
variable {Ω : Type} [Fintype Ω]

theorem prod_sum (p q : Ω → ℝ) :
    ∑ z : Ω × Ω, p z.1 * q z.2 = (∑ x, p x) * ∑ y, q y := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum Finset.univ q (p x)).symm

variable {d L : ℕ} (h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem independent {A B : Finset (TorusSite d L)} (ha : A ⊆ I) (hd : Disjoint A B)
    (a : Spin ↥A) (b : Spin ↥B) :
    let p := pin 0 h β I τ
    mass p (fun x => (view A x, view B x)) (a,b) =
      mass p (view A) a * mass p (view B) b := by
  let p := pin 0 h β I τ
  let f (x : Spin (TorusSite d L)) := if view A x = a then p x else 0
  let g (x : Spin (TorusSite d L)) := if view B x = b then p x else 0
  let u (x : Spin (TorusSite d L)) := if (view A x,view B x) = (a,b) then p x else 0
  change (∑ x, u x) = (∑ x, f x) * ∑ y, g y
  have ht : ∑ x, p x = 1 := pin_one _ _ _ _ _
  calc
    _ = (∑ x, u x) * ∑ y, p y := by rw [ht,mul_one]
    _ = _ := by
      rw [←prod_sum,←prod_sum]
      symm
      refine Fintype.sum_equiv (swapPair A) _ _ ?_
      rintro ⟨x,y⟩
      simp only [swapPair,Equiv.coe_fn_mk,f,g,u,cross_in,cross_out hd,Prod.mk.injEq]
      by_cases hx : view A x = a
      · by_cases hy : view B y = b
        · simp only [hx,hy,ite_true,true_and,p]
          exact (cross_symm h β I τ ha x y).symm
        · simp [hy]
      · simp [hx]

end
end IsingStability.Stopped.Ent
