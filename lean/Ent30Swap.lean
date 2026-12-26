import Wing30Test

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

open Wing
variable {V : Type} [DecidableEq V]

def cross (A : Finset V) (x y : Spin V) : Spin V := fun i => if i ∈ A then x i else y i

def swapPair (A : Finset V) : Spin V × Spin V ≃ Spin V × Spin V where
  toFun z := (cross A z.1 z.2,cross A z.2 z.1)
  invFun z := (cross A z.1 z.2,cross A z.2 z.1)
  left_inv z := by
    ext i <;> by_cases h : i ∈ A <;> simp [cross,h]
  right_inv z := by
    ext i <;> by_cases h : i ∈ A <;> simp [cross,h]

theorem cross_in (A : Finset V) (x y : Spin V) : view A (cross A x y) = view A x :=
  (view_iff _ _ _).mpr (fun _ hi => ite_eq_left hi)

theorem cross_out {A B : Finset V} (hd : Disjoint A B) (x y : Spin V) :
    view B (cross A x y) = view B y :=
  (view_iff _ _ _).mpr (fun _ hi => ite_eq_right (fun h => Finset.disjoint_left.mp hd h hi))

theorem cross_pin {A I : Finset V} (ha : A ⊆ I) (τ x y : Spin V) :
    (∀ i, i ∉ I → cross A x y i = τ i) ↔ (∀ i, i ∉ I → y i = τ i) := by
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  simp only [cross,ite_eq_right (show i ∉ A from fun h => hi (ha h))]

variable {d L : ℕ} (h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem cross_field (A : Finset (TorusSite d L)) (x y : Spin (TorusSite d L)) :
    graphEnergy torusNbr 0 h (cross A x y) + graphEnergy torusNbr 0 h (cross A y x) =
      graphEnergy torusNbr 0 h x + graphEnergy torusNbr 0 h y := by
  simp [graphEnergy,isingEnergy,isingBond,neighborWeight,←neg_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [cross,hi,add_comm]

theorem cross_symm {A : Finset (TorusSite d L)} (ha : A ⊆ I) (x y : Spin (TorusSite d L)) :
    pin 0 h β I τ (cross A x y) * pin 0 h β I τ (cross A y x) =
      pin 0 h β I τ x * pin 0 h β I τ y := by
  simp only [pin,cross_pin ha]
  split_ifs <;> try simp only [mul_zero,zero_mul]
  rw [div_mul_div_comm,div_mul_div_comm,←Real.exp_add,←Real.exp_add,←mul_add,←mul_add,
    cross_field]

end
end IsingStability.Stopped.Ent
