import Peierls28Bridge

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {n k : ℕ} {A : Finset Bond}

def previous (e : Bond) : Bond := (phaseMove e.1 (e.2,false),e.2)

def advance (e : Bond) : Bond := (tip e,e.2)

theorem previous_inj : Function.Injective previous := by
  have h : Function.LeftInverse advance previous := fun e => Prod.ext (undo_step e.1 e.2 false) rfl
  exact h.injective

theorem previous_iff {s : Finset Bond} (e : Bond) :
    e ∈ s.image previous ↔ advance e ∈ s := by
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    rwa [show advance (previous f) = f from Prod.ext (undo_step f.1 f.2 false) rfl]
  intro he
  exact Finset.mem_image.mpr ⟨advance e,he,Prod.ext (undo_step e.1 e.2 true) rfl⟩

theorem boundary_card (s : Finset Bond) (h : ∀ e : Bond, e ∈ A ↔
    ((e ∈ s ∧ advance e ∉ s) ∨ (advance e ∈ s ∧ e ∉ s))) :
    A.card = 2*(s \ s.image previous).card := by
  let t := s.image previous
  have he : A = (s \ t) ∪ (t \ s) := by
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff,t,previous_iff,h]
  have hd : Disjoint (s \ t) (t \ s) := by
    exact Finset.disjoint_left.mpr fun _ hs ht =>
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp ht).1
  have hc : (t \ s).card = (s \ t).card := by
    rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm,
      show t.card = s.card from Finset.card_image_of_injective _ previous_inj]
  rw [he, Finset.card_union_of_disjoint hd,hc,two_mul]

theorem two_exits (S : Finset (PhaseSite 2)) (hn : S.Nonempty) :
    1 < ((S ×ˢ (Finset.univ : Finset (Fin 2))) \
      (S ×ˢ (Finset.univ : Finset (Fin 2))).image previous).card := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image S (fun z => z 0 + z 1) hn
  have hout (j : Fin 2) : tip (z,j) ∉ S := by
    intro h
    have ha := hm _ h
    fin_cases j <;> norm_num [tip,phaseMove,Function.update_of_ne] at ha
  have hs (j : Fin 2) : (z,j) ∈ ((S ×ˢ (Finset.univ : Finset (Fin 2))) \
      (S ×ˢ (Finset.univ : Finset (Fin 2))).image previous) := by
    simp only [Finset.mem_sdiff,previous_iff,advance,Finset.mem_product]
    exact ⟨⟨hz,Finset.mem_univ _⟩,fun h => hout j h.1⟩
  exact Finset.one_lt_card.mpr ⟨_,hs 0,_,hs 1,fun h =>
    (show (0:Fin 2) ≠ 1 by decide) (congrArg Prod.snd h)⟩

/-- Both orientations of the boundary occur equally often. At a maximizer
of the sum of coordinates, both positive directions leave the minus set. -/
theorem admissible_length (hk : 0 < k) (hA : A ∈ Candidates n k) :
    ∃ j : ℕ, k = 2*(j+2) := by
  obtain ⟨hc,y,hy,hs⟩ := candidates_spec hA
  let S := (cube 2 n).filter fun z => y z = false
  let s := S ×ˢ (Finset.univ : Finset (Fin 2))
  have hS (z) : z ∈ S ↔ y z = false := by
    rw [Finset.mem_filter]
    refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
    by_contra hn
    exact Bool.false_ne_true (hz.symm.trans (hy z hn))
  have ht : A.card = 2*(s \ s.image previous).card := by
    apply boundary_card
    intro e
    simp only [s,advance,Finset.mem_product,Finset.mem_univ,and_true,hS,← hs]
    cases y e.1 <;> cases y (tip e) <;> decide
  have hn : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hm : A.card = 0 := by simpa [s,he] using ht
    omega
  have hl : 1 < (s \ s.image previous).card := two_exits S hn
  exact ⟨(s \ s.image previous).card - 2,by omega⟩

end Susc.Free.Pei
end
end IsingStability.Stopped
