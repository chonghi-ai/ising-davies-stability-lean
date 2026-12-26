import Switch27Flip
import Cut27Defs

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {V L : Type} {p q : L → V} {A B E P : Finset L} {e : L} {a b c : V}

theorem edge_square (z : Bool) : spinSign z * spinSign z = 1 := by
  cases z <;> norm_num [spinSign]

theorem mark_one (p q : L → V) (A : Finset L) (x : Spin V) :
    char p q A x * char p q A x = 1 := by
  rw [char,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [mul_mul_mul_comm,edge_square,edge_square,mul_one]

variable [DecidableEq L]

theorem char_toggle (p q : L → V) (A B : Finset L) (x : Spin V) :
    char p q (A ∆ B) x = char p q A x * char p q B x := by
  have h : A ∆ B = (A ∪ B) \ (A ∩ B) := symmDiff_eq_sup_sdiff_inf _ _
  have hs : A ∩ B ⊆ A ∪ B := fun _ hk => Finset.mem_union.mpr
    (.inl (Finset.mem_inter.mp hk).1)
  have ht : char p q (A ∆ B) x * char p q (A ∩ B) x = char p q (A ∪ B) x := by
    rw [h]
    exact Finset.prod_sdiff hs
  have hu : char p q (A ∪ B) x * char p q (A ∩ B) x = char p q A x * char p q B x :=
    Finset.prod_union_inter
  rw [← hu,← ht,mul_assoc,mark_one,mul_one]

theorem char_append (h : Sources p q A a b) (g : Sources p q B b c) :
    Sources p q (A ∆ B) a c := by
  intro x
  rw [char_toggle,h x,g x,← mul_assoc,mul_assoc (spinSign (x a)),edge_square,mul_one]

omit [DecidableEq L] in
theorem char_reverse (h : Sources p q A a b) : Sources p q A b a := by
  intro x
  rw [h x,mul_comm]

omit [DecidableEq L] in
theorem char_single (p q : L → V) (e : L) : Sources p q {e} (p e) (q e) := by
  intro x
  simp [char]

theorem char_change (he : e ∈ A) (hp : e ∉ P) (h : Sources p q A a b)
    (g : Sources p q P a (p e)) : Sources p q ((A ∆ P).erase e) (q e) b := by
  have hc := char_append (char_reverse (char_single p q e)) (char_append (char_reverse g) h)
  have hs : {e} ∆ (P ∆ A) = (A ∆ P).erase e := by
    rw [symmDiff_comm P A,symmDiff_of_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_symmDiff.mpr (.inl ⟨he,hp⟩)) : ({e} : Finset L) ⊆ A ∆ P),
      Finset.sdiff_singleton_eq_erase]
  exact hs ▸ hc

theorem char_change_other (h : Sources p q B a a) (g : Sources p q P a c) :
    Sources p q (B ∆ P) a c := char_append h g

end Susc.Free.SL
end
end IsingStability.Stopped
