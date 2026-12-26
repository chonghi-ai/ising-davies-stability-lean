import PathDefs

/-!
# The initial flip and the comparison chart

Both copies start with the same shared configuration. The first is
flipped at the centre of the core, keeping exactly the original exterior
matrix. The initial discrepancy is the singleton consisting of the centre.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Start
variable {C S W : Type} [DecidableEq C] [DecidableEq S]
    (c : C) (η : Label C S) (ρ : Block W)

def initialPair : Live C S := (((flipAt (.inl c) η).1, η.1), η.2)

def initialBlocks : Live C S → Block W := atom (initialPair c η) ρ

theorem incl_initialPair :
    incl (initialPair c η) = (flipAt (.inl c) η, η) := rfl

theorem initialPair_diff :
    diffSites (incl (initialPair c η)).1 (incl (initialPair c η)).2 =
      ({Sum.inl c} : Set (C ⊕ S)) := by
  rw [incl_initialPair]
  ext k
  change (bit k (writeSpin (.inl c) η (!(bit (.inl c) η))) ≠ bit k η) ↔ k = Sum.inl c
  by_cases h : k = Sum.inl c
  · subst k
    rw [bit_write]
    cases bit (.inl c) η <;> simp
  · simp only [bit, writeSpin_full, Function.update_of_ne h, ne_eq, not_true_eq_false, h]

theorem initialBlocks_diff (x : Live C S) (hx : initialBlocks c η ρ x ≠ 0) :
    diffSites (incl x).1 (incl x).2 ⊆ ({Sum.inl c} : Set (C ⊕ S)) := by
  have he : initialPair c η = x := by
    by_contra h
    exact hx (by rw [initialBlocks, atom_apply, ite_eq_right h])
  rw [← he, initialPair_diff]

theorem initialBlocks_pos [Fintype W] (hρ : psd ρ) :
    ∀ i, psd (initialBlocks c η ρ i) :=
  atom_pos (psd_cone W) hρ (initialPair c η)

variable [Fintype C] [Fintype S]

theorem initialBlocks_trace [Fintype W] :
    (∑ i, matrixTrace W (initialBlocks c η ρ i)) = matrixTrace W ρ :=
  total_atom (matrixTrace W) (initialPair c η) ρ

theorem initialBlocks_first :
    survivorMarginal .first (initialBlocks c η ρ) = atom (flipAt (.inl c) η) ρ := by
  rw [initialBlocks, survivorMarginal, LinearMap.comp_apply, push_atom, push_atom, incl_initialPair]
  rfl

theorem initialBlocks_second :
    survivorMarginal .second (initialBlocks c η ρ) = atom η ρ := by
  rw [initialBlocks, survivorMarginal, LinearMap.comp_apply, push_atom, push_atom, incl_initialPair]
  rfl

end Start

variable {d L b : ℕ}

def centerCore (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) : CoreAt (torusDepth j) R :=
  ⟨j, by rw [torusDepth_self]; omega⟩

theorem centerCore_site (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) :
    depthChart (torusDepth j) R (.inl (.inl (centerCore j R hr))) = j := rfl

theorem torus_innerMap (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) :
    innerMap (torusShell d L hL j R) (comparisonBallEmbedding j R hb) =
      comparisonEmbedding hL j R hl hb := by
  apply Function.Embedding.ext
  intro i
  rfl

theorem torus_matchesBall (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β : ℝ) :
    matchesBall (torusShell d L hL j R) (comparisonBallEmbedding j R hb)
      (pBall (torusShell d L hL j R) J h β) (torusProb J h β) := by
  intro i σ
  exact comparisonEmbedding_prob hL j R hl hb J h β σ i

end
end IsingStability.Stopped
