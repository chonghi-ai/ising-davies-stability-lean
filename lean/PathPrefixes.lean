import ForwardWord
import BackwardWord
import PrefixSets
import InitialPair

/-!
# Lemma 4.7 at every cut of one fixed word

At step m the survivor array and the extreme classical configurations use
the first m letters. The cone uses the remaining n-m letters. The only
condition on a terminal test set is that its entire backward cone is core.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ) (hδ : 0 ≤ δ)
    {n : ℕ} (a : Fin n → Toss V s) (c : C) (η : Label C S) (ρ : Block W)

include hδ in
theorem infection_at_prefix {m : ℕ} (hm : m ≤ n) :
    diffBound (infection g ψ s (pathPrefix a hm) {.inl c})
      (pathRun g ψ s J h β H δ (pathPrefix a hm) (initialBlocks c η ρ)) :=
  pathRun_diff g ψ s J h β H δ hδ _ _ _ (initialBlocks_diff c η ρ)

include hδ in
theorem trace_of_no_infection (hH : IsGKLS H)
    (hI : coreOnly (infection g ψ s a {.inl c})) :
    (∑ z, matrixTrace W (pathRun g ψ s J h β H δ a (initialBlocks c η ρ) z)) =
      matrixTrace W ρ :=
  (pathRun_trace g ψ s J h β H δ hδ hH a _ _ (initialBlocks_diff c η ρ) hI).trans
    (initialBlocks_trace c η ρ)

include hδ in
theorem trace_at_prefix (hH : IsGKLS H)
    (hI : coreOnly (infection g ψ s a {.inl c})) {m : ℕ} (hm : m ≤ n) :
    (∑ z, matrixTrace W
      (pathRun g ψ s J h β H δ (pathPrefix a hm) (initialBlocks c η ρ) z)) =
      matrixTrace W ρ :=
  trace_of_no_infection g ψ s J h β H δ hδ (pathPrefix a hm) c η ρ hH
    (coreOnly_subset (infection_prefix_subset g ψ s a hm _) hI)

variable [DecidableEq V] (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)

include hδ hJ hβ hq in
/-- Equation (4.8) for arbitrary terminal sets, including both endpoints. -/
theorem sandwich_at_prefix (K : Set (C ⊕ S)) (hK : coreOnly (backCone g ψ s a K))
    {m : ℕ} (hm : m ≤ n) (y : LiveBlocks C S W) (z : Live C S)
    (hz : pathRun g ψ s J h β H δ (pathPrefix a hm) y z ≠ 0) :
    pairBetween ψ (backCone g ψ s (pathSuffix a hm) K)
      (heatRun q s (pathPrefix a hm) (fun _ => false))
      (heatRun q s (pathPrefix a hm) (fun _ => true)) z := by
  rw [backCone_split g ψ s a hm K] at hK
  exact pathRun_sandwich g ψ s J h β H δ hδ hJ hβ q hq _ _ hK y z hz

include hδ hJ hβ hq in
theorem agree_on_good_cone (k : C) (hK : coreOnly (backCone g ψ s a {.inl k}))
    (he : heatRun q s a (fun _ => true) (ψ (.inl k)) =
      heatRun q s a (fun _ => false) (ψ (.inl k)))
    (y : LiveBlocks C S W) (z : Live C S) (hz : pathRun g ψ s J h β H δ a y z ≠ 0) :
    bit (.inl k) (incl z).1 = bit (.inl k) (incl z).2 :=
  pairBetween_agree ψ _ _ _ z
    (pathRun_sandwich g ψ s J h β H δ hδ hJ hβ q hq a _ hK y z hz)
    (.inl k) rfl he

end
end IsingStability.Stopped
