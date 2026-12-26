import Switch27Parity

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {V L : Type} [DecidableEq L] {p q : L → V} {D P : Finset L} {a u v : V}
  {U : Set V} {e : L}

/-- A simple path of labelled bonds. The two last arguments retain all visited
vertices and used bond labels. Traversal works in either orientation. -/
inductive Walk (p q : L → V) (D : Finset L) (a : V) : V → Set V → Finset L → Prop
  | nil : Walk p q D a a {a} ∅
  | step {u v : V} {U : Set V} {P : Finset L} {e : L} :
      Walk p q D a u U P → e ∈ D →
      (p e = u ∧ q e = v ∨ p e = v ∧ q e = u) → v ∉ U →
      Walk p q D a v (insert v U) (insert e P)

def Joined (p q : L → V) (D : Finset L) (a v : V) : Prop :=
  ∃ U P, Walk p q D a v U P

theorem walk_sites (w : Walk p q D a u U P) :
    u ∈ U ∧ ∀ i ∈ P, p i ∈ U ∧ q i ∈ U := by
  induction w with
  | nil => simp
  | @step u v U P e w _ hx _ ih =>
    refine ⟨Set.mem_insert _ _,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|h
    · rcases hx with (⟨hl,hr⟩|⟨hl,hr⟩) <;> simp [hl,hr,ih.1]
    exact ⟨Set.mem_insert_of_mem _ (ih.2 i h).1, Set.mem_insert_of_mem _ (ih.2 i h).2⟩

theorem walk_parity (w : Walk p q D a u U P) :
    P ⊆ D ∧ Sources p q P a u := by
  induction w with
  | nil =>
    refine ⟨Finset.empty_subset _,fun x => ?_⟩
    simp [char,edge_square]
  | @step u v U P e w he hv hf ih =>
    have h : e ∉ P := by
      intro hi
      obtain ⟨hp,hq⟩ := (walk_sites w).2 e hi
      rcases hv with (⟨_,rfl⟩|⟨rfl,_⟩)
      · exact hf hq
      exact hf hp
    have hs : Sources p q {e} u v := by
      rcases hv with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact char_single p q e
      exact char_reverse (char_single p q e)
    have hz : P ∆ {e} = insert e P := by
      rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_right.mpr h),
        Finset.union_comm,Finset.singleton_union]
    exact ⟨Finset.insert_subset he ih.1,hz ▸ char_append ih.2 hs⟩

theorem walk_prefix (w : Walk p q D a u U P) (hv : v ∈ U) : Joined p q D a v := by
  induction w with
  | nil =>
    rw [Set.mem_singleton_iff.mp hv]
    exact ⟨_,_,Walk.nil⟩
  | step w he hx hf ih =>
    rcases Set.mem_insert_iff.mp hv with rfl|h
    · exact ⟨_,_,w.step he hx hf⟩
    exact ih h

theorem joined_step (h : Joined p q D a u) (he : e ∈ D)
    (hv : p e = u ∧ q e = v ∨ p e = v ∧ q e = u) : Joined p q D a v := by
  obtain ⟨U,P,w⟩ := h
  by_cases hf : v ∈ U
  · exact walk_prefix w hf
  exact ⟨_,_,w.step he hv hf⟩

theorem joined_edge (p q : L → V) (a : V) (he : e ∈ D) :
    Joined p q D a (p e) ↔ Joined p q D a (q e) :=
  ⟨fun h => joined_step h he (.inl ⟨rfl,rfl⟩),fun h => joined_step h he (.inr ⟨rfl,rfl⟩)⟩

theorem joined_inside {S : V → Prop} (ha : S a) (hi : ∀ i ∈ D, S (p i) ∧ S (q i))
    (h : Joined p q D a v) : S v := by
  obtain ⟨U,P,w⟩ := h
  cases w with
  | nil => exact ha
  | step _ he hx _ =>
    rcases hx with (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact (hi _ he).2
    exact (hi _ he).1

end Susc.Free.SL
end
end IsingStability.Stopped
