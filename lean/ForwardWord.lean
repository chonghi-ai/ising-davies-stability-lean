import PathRun
import PathSets
import InfectionStep

/-!
# Lemma 4.7(i),(ii) on an arbitrary starting support

A surviving output can come from several labels. The proof needs just one
nonzero input for each nonzero output. To conserve trace we check *every*
nonzero input, including those that could have been deleted.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V W : Type}

def diffBound (U : Set (C ⊕ S)) (y : LiveBlocks C S W) : Prop :=
  ∀ x, y x ≠ 0 → diffSites (incl x).1 (incl x).2 ⊆ U

variable [Fintype C] [Fintype S] [DecidableEq C] [DecidableEq S] [Fintype W]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ) (hδ : 0 ≤ δ)

include hδ in
theorem commonRun_diff (U : Set (C ⊕ S)) (y : LiveBlocks C S W) (hy : diffBound U y) :
    diffBound U (commonRun H δ y) := by
  intro z hz
  obtain ⟨x,hx,hxz⟩ := commonBlock_witness (restrictedGen H) δ hδ y z hz
  rw [← diffSites_same_core x z hxz]
  exact hy x hx

include hδ in
theorem pathStep_diff (t : Toss V s) (U : Set (C ⊕ S))
    (y : LiveBlocks C S W) (hy : diffBound U y) :
    diffBound (infect g (selected g ψ t.1) U) (pathStep g ψ s J h β H δ t y) := by
  have hc := commonRun_diff H δ hδ U y hy
  cases he : selected g ψ t.1 with
  | none =>
    rw [pathStep_none g ψ s J h β H δ t he]
    exact hc
  | some i =>
    rw [pathStep_some g ψ s J h β H δ t i he]
    intro z hz
    obtain ⟨x,hx,hxz⟩ := markedGain_witness _ _ _ _ z hz
    have hd := markedPair_diff g J h β i (Midpoint.mark s t.2.val) x U (hc x hx)
    dsimp only at hd
    rw [hxz] at hd
    exact hd

include hδ in
theorem pathStep_trace (hH : IsGKLS H) (t : Toss V s) (U : Set (C ⊕ S))
    (y : LiveBlocks C S W) (hy : diffBound U y)
    (hU : coreOnly (infect g (selected g ψ t.1) U)) :
    (∑ z, matrixTrace W (pathStep g ψ s J h β H δ t y z)) =
      ∑ z, matrixTrace W (y z) := by
  have hc := commonRun_diff H δ hδ U y hy
  have ht : (∑ z, matrixTrace W (commonRun H δ y z)) = ∑ z, matrixTrace W (y z) :=
    commonBlock_trace H hH δ hδ y
  cases he : selected g ψ t.1 with
  | none =>
    rw [pathStep_none g ψ s J h β H δ t he]
    exact ht
  | some i =>
    rw [he] at hU
    rw [pathStep_some g ψ s J h β H δ t i he]
    refine Eq.trans (markedGain_trace_eq _ _ _ _ ?_) ht
    exact fun x hx => markedPair_no_exit g J h β i _ x U (hc x hx) hU

include hδ in
/-- Forward containment needs only the locality of the thresholds. -/
theorem pathRun_diff {n : ℕ} (a : Fin n → Toss V s) (U : Set (C ⊕ S))
    (y : LiveBlocks C S W) (hy : diffBound U y) :
    diffBound (infection g ψ s a U) (pathRun g ψ s J h β H δ a y) := by
  induction n generalizing U y with
  | zero => rwa [pathRun_zero, infection_zero]
  | succ n ih =>
    rw [pathRun_tail, infection_tail]
    exact ih _ _ _ (pathStep_diff g ψ s J h β H δ hδ _ U y hy)

include hδ in
/-- Conservation of complex trace holds even on signed starting arrays. -/
theorem pathRun_trace (hH : IsGKLS H) {n : ℕ} (a : Fin n → Toss V s)
    (U : Set (C ⊕ S)) (y : LiveBlocks C S W) (hy : diffBound U y)
    (hU : coreOnly (infection g ψ s a U)) :
    (∑ z, matrixTrace W (pathRun g ψ s J h β H δ a y z)) =
      ∑ z, matrixTrace W (y z) := by
  induction n generalizing U y with
  | zero => rw [pathRun_zero]
  | succ n ih =>
    rw [pathRun_tail]
    rw [infection_tail] at hU
    have hfirst := coreOnly_subset (infection_includes g ψ s (Fin.tail a) _) hU
    exact (ih _ _ _ (pathStep_diff g ψ s J h β H δ hδ _ U y hy) hU).trans
      (pathStep_trace g ψ s J h β H δ hδ hH _ U y hy hfirst)

end
end IsingStability.Stopped
