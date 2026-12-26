import ClockLawInput
import WindowBetween

/-!
# Lifting a scalar response to terminal configurations

On a word with an unforced outcome, combine a lawful zero witness
and a lawful one witness. A forced outcome needs a single atom.
The construction is finite for each ring count.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (x : A)

theorem response_witnesses (z : ∀ n, (Fin n → Toss A s) → ℝ)
    (hz : LocalResponse s p depth k x z) (n : ℕ) (a : Fin n → Toss A s) :
    ∃ U V, localHistory s p depth k a U ∧ localHistory s p depth k a V ∧
      (1-z n a)*terminalEvent x U + z n a*terminalEvent x V = z n a := by
  let P := periodicEnds s p a
  have hp := periodic_history s p depth k a
  by_cases hu : ∃ U, localHistory s p depth k a U ∧ U true x = U false x
  · obtain ⟨U,hl,he⟩ := hu
    by_cases hv : ∃ V, localHistory s p depth k a V ∧ V true x ≠ V false x
    · obtain ⟨V,hr,hn⟩ := hv
      exact ⟨U,V,hl,hr,by simp [terminalEvent,eventFlag,he,hn]⟩
    · push Not at hv
      have h0 := (hz n a).2 0 (fun W hW => by simp [eventFlag,hv W hW])
      exact ⟨U,U,hl,hl,by simp [h0,terminalEvent,eventFlag,he]⟩
  · push Not at hu
    have h1 := (hz n a).2 1 (fun W hW => by simp [eventFlag,hu W hW])
    exact ⟨P,P,hp,hp,by simp [h1,terminalEvent,eventFlag,show P true x ≠ P false x from hu _ hp]⟩

theorem response_atoms (z : ∀ n, (Fin n → Toss A s) → ℝ)
    (hz : LocalResponse s p depth k x z) (n : ℕ) (a : Fin n → Toss A s) :
    ∃ q : (Bool → Spin A) → ℝ, (∀ W, 0 ≤ q W) ∧ (∑ W, q W) = 1 ∧
      (∀ W, 0 < q W → localHistory s p depth k a W) ∧ terminalMoment x q = z n a := by
  obtain ⟨U,V,hu,hv,he⟩ := response_witnesses s p depth k x z hz n a
  refine ⟨fun W => (if W = U then 1-z n a else 0) + (if W = V then z n a else 0),
    ?_,?_,?_,?_⟩
  · intro W
    apply add_nonneg
    · split
      · exact sub_nonneg.mpr (hz n a).1.2
      · exact le_rfl
    · split
      · exact (hz n a).1.1
      · exact le_rfl
  · simp [Finset.sum_add_distrib]
  · intro W hw
    by_cases h : W = U
    · exact h.symm ▸ hu
    by_cases hh : W = V
    · exact hh.symm ▸ hv
    simp [h,hh] at hw
  · simpa [terminalMoment,add_mul,Finset.sum_add_distrib,ite_mul] using he

end
end IsingStability.Stopped

