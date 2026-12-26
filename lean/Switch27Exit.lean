import Switch27Walk

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {V L : Type} [DecidableEq L] {p q : L → V} {H E T A B : Finset L}
  {a b : V} {S : V → Prop} {t : ℝ} {e : L}

def Exit (p q : L → V) (E T : Finset L) (a : V) (A B : Finset L) (e : L) : Prop :=
  e ∈ T ∧ e ∈ A ∧ e ∉ E ∧ Joined p q (singles E A B) a (p e)

/-- Flip precisely the connected component of the first source among the
internal singly coloured labels. A nonzero source parity forces an exit. -/
theorem exit_exists (ha : S a) (hb : ¬ S b)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e))
    (hA : A ∈ sector p q H a b) (hB : B ∈ sector p q E a a) :
    ∃ e, Exit p q E T a A B e := by
  classical
  obtain ⟨hA,sa⟩ := Finset.mem_filter.mp hA
  obtain ⟨hB,sb⟩ := Finset.mem_filter.mp hB
  have haH := Finset.mem_powerset.mp hA
  have hbE := Finset.mem_powerset.mp hB
  let D := singles E A B
  let C := Joined p q D a
  have hC : ∀ v, C v → S v := fun _ h => joined_inside ha
    (fun i hi' => hi i (Finset.mem_inter.mp hi').2) h
  have ca : C a := ⟨_,_,Walk.nil⟩
  have cb : ¬ C b := fun h => hb (hC _ h)
  let x : Spin V := fun v => decide (C v)
  by_contra h
  have hc : ∀ i ∈ A ∆ B, C (p i) ↔ C (q i) := by
    intro i hu
    by_cases hE : i ∈ E
    · exact joined_edge p q a (show i ∈ D from Finset.mem_inter.mpr ⟨hu,hE⟩)
    have hiA : i ∈ A := (Finset.mem_symmDiff.mp hu).elim And.left fun hb' =>
      False.elim (hE (hbE hb'.1))
    have hiH : i ∈ H := haH hiA
    constructor
    · intro hp
      obtain ⟨ht,_⟩ := hx i hiH hE (.inl (hC _ hp))
      exact False.elim (h ⟨i,ht,hiA,hE,hp⟩)
    intro hq
    exact False.elim ((hx i hiH hE (.inr (hC _ hq))).2.2 (hC _ hq))
  have ht : char p q (A ∆ B) x = 1 := by
    refine Finset.prod_eq_one fun i hu => ?_
    have hz : x (p i) = x (q i) := by simp only [x,hc i hu]
    rw [hz,edge_square]
  rw [char_toggle,sa x,sb x,edge_square,mul_one] at ht
  norm_num [x,ca,cb,spinSign] at ht

end Susc.Free.SL
end
end IsingStability.Stopped
