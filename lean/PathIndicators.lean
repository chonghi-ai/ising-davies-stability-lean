import Lemma47
import DiscrepancyMass

/-!
# Branchwise indicators used after Lemma 4.7

These bounds have no independence hypothesis. They concern a single word
with a common history for the stopped dynamics and the extremal chains.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ)
    (hH : IsGKLS H) (hδ : 0 ≤ δ)
    {n : ℕ} (a : Fin n → Toss V s) (c : C) (η : Label C S) (ρ : Block W)
    (hρ : psd ρ) (htrace : matrixTrace W ρ = 1)

include hH hδ hρ htrace

theorem path_discrepancy_forward (k : C ⊕ S) :
    discrepancyMass k (pathRun g ψ s J h β H δ a (initialBlocks c η ρ)) ≤
      if k ∈ infection g ψ s a {.inl c} then 1 else 0 := by
  split
  · exact (pathRun_discrepancy_mem g ψ s J h β H δ hH hδ a c η ρ hρ htrace k).2
  · rename_i hn
    refine le_of_eq (discrepancyMass_zero _ _ ?_)
    intro x hx
    have hsub := pathRun_diff g ψ s J h β H δ hδ a _ _ (initialBlocks_diff c η ρ) x hx
    exact not_ne_iff.mp (fun h => hn (hsub h))

theorem path_exit_indicator :
    let y := pathRun g ψ s J h β H δ a (initialBlocks c η ρ)
    1 - (∑ x, matrixTrace W (y x)).re ≤
      if coreOnly (infection g ψ s a {.inl c}) then 0 else 1 := by
  intro y
  split
  · rename_i hI
    have ht := trace_of_no_infection g ψ s J h β H δ hδ a c η ρ hH hI
    unfold y
    rw [ht, htrace, Complex.one_re, sub_self]
  · apply sub_le_self
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => psd_trace_nonneg
      (pathRun_pos g ψ s J h β H δ hH hδ a _ (initialBlocks_pos c η ρ hρ) i)

variable [DecidableEq V] (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)

include hJ hβ hq in
theorem path_discrepancy_backward (k : C) :
    discrepancyMass (.inl k) (pathRun g ψ s J h β H δ a (initialBlocks c η ρ)) ≤
      (if coreOnly (backCone g ψ s a {.inl k}) then 0 else 1) +
      (if heatRun q s a (fun _ => true) (ψ (.inl k)) ≠
        heatRun q s a (fun _ => false) (ψ (.inl k)) then 1 else 0) := by
  have hu := (pathRun_discrepancy_mem g ψ s J h β H δ hH hδ a c η ρ hρ htrace (.inl k)).2
  split
  · rename_i hK
    rw [zero_add]
    split
    · exact hu
    · rename_i he
      exact le_of_eq (discrepancyMass_zero _ _
        (agree_on_good_cone g ψ s J h β H δ hδ a hJ hβ q hq k hK (not_ne_iff.mp he) _))
  · exact hu.trans (le_add_of_nonneg_right (by split <;> norm_num))

end
end IsingStability.Stopped
