import ClockMeasureRational

/-! # Finite families of rational or real observations, allowing repeats -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


theorem insert_rat (q : Time) (l : List Time) (hl : valid (l.map asSpan)) :
    ∃ k : List Time, valid (k.map asSpan) ∧ seen (asSpan q) (k.map asSpan) ∧
      Contains (l.map asSpan) (k.map asSpan) ∧
      (top (k.map asSpan)).val = max (stamp q) (top (l.map asSpan)).val := by
  induction l with
  | nil =>
    rcases (asSpan q).property.eq_or_lt with hz|hp
    · exact ⟨[],trivial,Subtype.ext hz.symm,fun _ h => h,(max_eq_right hz.ge).symm⟩
    exact ⟨[q],⟨trivial,hp⟩,Or.inl rfl,fun _ h => Or.inr h,(max_eq_left hp.le).symm⟩
  | cons a l ih =>
    have hv : valid (l.map asSpan) ∧ (top (l.map asSpan)).val < stamp a := hl
    rcases lt_trichotomy (stamp q) (stamp a) with h|h|h
    · obtain ⟨k,hk,hq,hc,he⟩ := ih hv.1
      exact ⟨a::k,⟨hk,show (top (k.map asSpan)).val < stamp a by
        rw [he]; exact max_lt h hv.2⟩,Or.inr hq,contains_cons _ hc,(max_eq_right h.le).symm⟩
    · exact ⟨a::l,hl,Or.inl (Subtype.ext h),fun _ ht => ht,(max_eq_right h.le).symm⟩
    exact ⟨q::a::l,⟨hl,h⟩,Or.inl rfl,fun _ ht => Or.inr ht,(max_eq_left h.le).symm⟩

variable {I : Type}

theorem rational_cuts (f : I → Time) (s : Finset I) :
    ∃ l : List Time, valid (l.map asSpan) ∧ ∀ i ∈ s, seen (asSpan (f i)) (l.map asSpan) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],trivial,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,hl,he⟩ := ih
    obtain ⟨k,hk,hf,hc,_⟩ := insert_rat (f i) l hl
    refine ⟨k,hk,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hf
    exact hc _ (he j h)

theorem real_cuts (f : I → Span) (s : Finset I) :
    ∃ l : List Span, valid l ∧ ∀ i ∈ s, seen (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],trivial,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,hl,he⟩ := ih
    obtain ⟨k,hk,hf,⟨F⟩⟩ := insert_time (Nat.zero_lt_succ 0) 0 0 0 (f i) l hl
    refine ⟨k,hk,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hf
    exact F.old _ (he j h)

end ClockGrid
end
end IsingStability.Stopped
