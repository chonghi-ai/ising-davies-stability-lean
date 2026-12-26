import PathDefs

/-!
# Deterministic propagation for one interior mark

At an updated site, distinct output bits force a discrepancy among the
neighbours. This statement applies to the full output pair, including
pairs that would then be discarded on restriction to the shared layers.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E : Type}

/-- A common evolution may redistribute shared labels without changing the
set of discrepancies on a contributing pair of core labels. -/
theorem diffSites_same_core (x z : Live C S) (h : x.1 = z.1) :
    diffSites (incl x).1 (incl x).2 = diffSites (incl z).1 (incl z).2 := by
  apply Set.ext
  rintro (i | i)
  · change x.1.1 i ≠ x.1.2 i ↔ z.1.1 i ≠ z.1.2 i
    rw [h]
  · change x.2 i ≠ x.2 i ↔ z.2 i ≠ z.2 i
    simp

theorem pBall_local (g : ShellGraph C S E) (J h β : ℝ) (i : Inner g) (x y : Label C S)
    (he : ∀ l ∈ innerNbr g i, bit l x = bit l y) :
    pBall g J h β i x = pBall g J h β i y := by
  apply congrArg (isingProb β)
  unfold ballField graphField
  congr 2
  refine Finset.sum_congr rfl ?_
  rintro (l|e) hl
  · exact congrArg spinSign (he l hl)
  · exact (inner_neighbours g i e hl).elim

variable [DecidableEq C] [DecidableEq S] (g : ShellGraph C S E)
    (J h β : ℝ) (i : Inner g) (u : ℝ) (x : Live C S) (U : Set (C ⊕ S))
    (hx : diffSites (incl x).1 (incl x).2 ⊆ U)

include hx in
theorem markedPair_diff :
    let z := markedPair (pBall g J h β i) (writeSpin i.val) u x
    diffSites z.1 z.2 ⊆ infect g (some i) U := by
  intro z k hk
  change bit k z.1 ≠ bit k z.2 at hk
  dsimp only [z, markedPair] at hk
  by_cases hki : k = i.val
  · subst k
    refine Or.inr ⟨rfl, ?_⟩
    by_contra hnone
    have he : ∀ l ∈ innerNbr g i, bit l (incl x).1 = bit l (incl x).2 := by
      intro l hl
      by_contra hne
      exact hnone ⟨l, hl, hx hne⟩
    exact hk (by rw [bit_write, bit_write, pBall_local g J h β i _ _ he])
  · simp only [bit, writeSpin_full, Function.update_of_ne hki] at hk
    exact Or.inl (hx hk)

include hx in
theorem markedPair_no_exit (hU : coreOnly (infect g (some i) U)) :
    let z := markedPair (pBall g J h β i) (writeSpin i.val) u x
    z.1.2 = z.2.2 := by
  intro z
  funext s
  by_contra hne
  exact hU s (markedPair_diff g J h β i u x U hx (a := .inr s) hne)

end
end IsingStability.Stopped
