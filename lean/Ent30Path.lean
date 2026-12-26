import Ent30Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

theorem path_scalar {a b c m U V : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ V)
    (ha : (a-b)^2 ≤ U) (hb : (b-c)^2 ≤ m*V) :
    (a-c)^2 ≤ (m+1)*(U+V) := by
  rcases hm.eq_or_lt with h|h
  · have he : b-c = 0 := by
      rw [←h,zero_mul] at hb
      exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
    rw [←h,zero_add,one_mul,←sub_eq_zero.mp he]
    exact ha.trans (le_add_of_nonneg_right hv)
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg (m*(a-b)-(b-c)),mul_le_mul_of_nonneg_left ha
    (show 0 ≤ m*(m+1) by positivity),mul_le_mul_of_nonneg_left hb
    (show 0 ≤ m+1 by positivity)]

variable {V : Type} [DecidableEq V] (I : Finset V) (τ : Spin V) (F : Spin V → ℝ)

theorem path (G : V → ℝ) (hg : ∀ i, 0 ≤ G i)
    (hf : ∀ x : Spin V, (∀ i, i ∉ I → x i = τ i) → ∀ i ∈ I,
      (F (fullFlip i x) - F x)^2 ≤ G i)
    (A : Finset V) (hs : A ⊆ I) (x y : Spin V)
    (hx : ∀ i, i ∉ I → x i = τ i) (he : ∀ i, i ∉ A → x i = y i) :
    (F x - F y)^2 ≤ (A.card:ℝ) * ∑ i ∈ A, G i := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    have : x = y := funext fun i => he i (Finset.notMem_empty _)
    simp [this]
  | @insert i A hi ih =>
    have hsub : A ⊆ I := fun _ h => hs (Finset.mem_insert_of_mem h)
    have hI : i ∈ I := hs (Finset.mem_insert_self i A)
    let z := Function.update x i (y i)
    have hz : ∀ j, j ∉ I → z j = τ j := by
      intro j hj
      simpa only [z,Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hI))] using hx j hj
    have hu : ∀ j, j ∉ A → z j = y j := by
      intro j hj
      by_cases heq : j = i
      · subst j
        simp [z]
      rw [show z j = x j from Function.update_of_ne heq _ _]
      exact he j (by simp [heq,hj])
    have hm : (F x - F z)^2 ≤ G i := by
      by_cases hei : x i = y i
      · simpa [z,←hei] using hg i
      have hz' : y i = !(x i) := by
        cases h₁ : x i <;> cases h₂ : y i <;> simp_all
      have heq : z = fullFlip i x := by simp [z,hz',fullFlip]
      rw [heq,sub_sq_comm]
      exact hf x hx i hI
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,Finset.sum_insert hi]
    exact path_scalar (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => hg j)
      hm (ih hsub z hz hu)

end
end IsingStability.Stopped.Ent
