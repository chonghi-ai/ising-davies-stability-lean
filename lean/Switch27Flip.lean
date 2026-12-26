import Free26Shell
import Mathlib.Data.Finset.SymmDiff

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {L : Type} [DecidableEq L] {A B E P : Finset L} {e : L}

/-- Pick the edges with exactly one colour among the internal edges. -/
def singles (E A B : Finset L) := (A ∆ B) ∩ E

theorem singles_change (h : e ∉ E) (A B P : Finset L) :
    singles E ((A ∆ P).erase e) (B ∆ P) = singles E A B := by
  unfold singles
  have he : ((A ∆ P).erase e ∆ (B ∆ P)) ∩ E = ((A ∆ P) ∆ (B ∆ P)) ∩ E := by
    ext k
    by_cases hk : k = e
    · subst k; simp [h]
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_erase, hk, ne_eq,
      not_false_eq_true, true_and]
  rw [he,symmDiff_symmDiff_symmDiff_comm,symmDiff_self,symmDiff_bot]

theorem change_size (h : P ⊆ A ∆ B) :
    (A ∆ P).card + (B ∆ P).card = A.card + B.card := by
  have hu : (A ∆ P) ∪ (B ∆ P) = A ∪ B := by
    ext k
    have hk : k ∈ P → k ∈ A ∆ B := fun hk => h hk
    simp only [Finset.mem_union, Finset.mem_symmDiff] at *
    tauto
  have hi : (A ∆ P) ∩ (B ∆ P) = A ∩ B := by
    ext k
    have hk : k ∈ P → k ∈ A ∆ B := fun hk => h hk
    simp only [Finset.mem_inter, Finset.mem_symmDiff] at *
    tauto
  rw [← Finset.card_union_add_card_inter,hu,hi,Finset.card_union_add_card_inter]

theorem change_restore (he : e ∈ A) (hp : e ∉ P) :
    insert e ((A ∆ P).erase e) ∆ P = A := by
  rw [Finset.insert_erase (Finset.mem_symmDiff.mpr (.inl ⟨he,hp⟩)),
    symmDiff_symmDiff_cancel_right]

theorem change_weight (t : ℝ) (he : e ∈ A) (hp : e ∉ P) (hs : P ⊆ A ∆ B) :
    t ^ A.card * t ^ B.card = t * (t ^ ((A ∆ P).erase e).card * t ^ (B ∆ P).card) := by
  have h := Finset.card_erase_add_one (Finset.mem_symmDiff.mpr (.inl ⟨he,hp⟩))
  have hd := change_size hs
  rw [← pow_add,← pow_add,← pow_succ']
  congr 1
  omega

end Susc.Free.SL
end
end IsingStability.Stopped
