import Ent30Bernoulli
import Ent30Independent

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

open Wing
variable {d L : ℕ} (h β : ℝ) (I : Finset (TorusSite d L))

theorem product_tensor : Geo.P (Test 0 h β) I 2 := by
  induction I using Finset.induction_on with
  | empty => exact empty_product _ _
  | @insert i A hi ih =>
    have hi' : ({i} : Finset (TorusSite d L)) ⊆ insert i A := by simp
    have hA : A ⊆ insert i A := Finset.subset_insert _ _
    have hd : Disjoint ({i} : Finset (TorusSite d L)) A := by simpa
    have hu : insert i A \ ({i} : Finset (TorusSite d L)) = A := by
      ext j
      by_cases hj : j = i <;> simp [hj,hi]
    have hv : insert i A \ A = {i} := by
      ext j
      by_cases hj : j = i <;> simp [hj,hi]
    rintro H₀ W ⟨τ,F,rfl,rfl⟩
    have he := quasi (pin 0 h β (insert i A) τ) (view {i}) (view A) (fun x => F x^2)
      (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _) (fun _ => sq_nonneg _) (le_refl (0:ℝ))
      (by norm_num) (fun a b => by rw [independent h β _ τ hi' hd a b];simp)
    have hc := child 0 h β hi' τ F (c := 2) (by rw [hu]; exact ih)
    have hb := child 0 h β hA τ F (c := 2) (by rw [hv]; exact singleton_product h β i)
    simp only [sub_zero,mul_zero,div_one,one_mul] at he
    apply he.trans
    apply (add_le_add hc hb).trans
    rw [hu,hv,Finset.sum_singleton,Finset.sum_insert hi,add_comm (2*_)]
    exact le_of_eq (mul_add _ _ _).symm

theorem product (τ : Spin (TorusSite d L)) (F : Spin (TorusSite d L) → ℝ) :
    H (pin 0 h β I τ) (fun x => F x^2) ≤ 2 * ∑ i ∈ I, grad (pin 0 h β I τ) F i :=
  product_tensor h β I _ _ ⟨τ,F,rfl,rfl⟩

end
end IsingStability.Stopped.Ent
