import Ent30Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {V : Type} [DecidableEq V] {X Y : Finset V} {c : ℝ}

theorem telescope (f : Finset V → ℝ)
    (he : ∀ i ∈ X, ∀ A ⊆ X, i ∉ A → |f (insert i A) - f A| ≤ c) :
    |f X - f ∅| ≤ X.card * c := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hs : A ⊆ insert i A := Finset.subset_insert _ _
    have h1 := he i (Finset.mem_insert_self _ _) A hs hi
    have h2 := ih fun j hj B hb => he j (hs hj) B (hb.trans hs)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

theorem mixed (f : Finset V → ℝ) (hd : Disjoint X Y)
    (he : ∀ i ∈ X, ∀ j ∈ Y, ∀ A ⊆ X ∪ Y, i ∉ A → j ∉ A →
      |f (insert i (insert j A)) - f (insert j A) - (f (insert i A) - f A)| ≤ c) :
    |f (X ∪ Y) - f X - (f Y - f ∅)| ≤ X.card * (Y.card * c) := by
  let g := fun A => f (A ∪ Y) - f A
  rw [show f Y - f ∅ = g ∅ by simp [g]]
  apply telescope g
  intro i hi A ha hn
  let u := fun B => f (insert i (A ∪ B)) - f (A ∪ B)
  have h1 : |u Y - u ∅| ≤ Y.card * c := by
    apply telescope
    intro j hj B hb hne
    have hp : i ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim hn
      (fun h' => Finset.disjoint_left.mp hd hi (hb h'))
    have hq : j ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim
      (fun h' => Finset.disjoint_left.mp hd (ha h') hj) hne
    unfold u
    rw [Finset.union_insert]
    exact he i hi j hj _ (Finset.union_subset_union ha hb) hp hq
  unfold u at h1
  rw [Finset.union_empty] at h1
  unfold g
  rw [Finset.insert_union,sub_sub_sub_comm]
  exact h1

end
end IsingStability.Stopped.Wing
