import PathRun
import InitialPair

/-!
# The mass of discrepant surviving blocks at a site

This is the finite-branch observable used before the bounds on μ in
Lemma 4.1. A positive input may distribute among many output labels.
Their total discrepant mass is at most the full surviving trace.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Classical
noncomputable section

variable {C S W E V : Type} [DecidableEq C] [DecidableEq S] [Fintype C] [Fintype S] [Fintype W]

def discrepancyMass (k : C ⊕ S) (y : LiveBlocks C S W) : ℝ :=
  ∑ x, if k ∈ diffSites (incl x).1 (incl x).2 then (matrixTrace W (y x)).re else 0

theorem discrepancyMass_zero (k : C ⊕ S) (y : LiveBlocks C S W)
    (he : ∀ x, y x ≠ 0 → bit k (incl x).1 = bit k (incl x).2) :
    discrepancyMass k y = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : y x = 0
  · simp [h]
  · exact ite_eq_right (fun hm => hm (he x h))

theorem discrepancyMass_shared (i : S) (y : LiveBlocks C S W) :
    discrepancyMass (.inr i) y = 0 :=
  discrepancyMass_zero _ _ (fun _ _ => rfl)

theorem discrepancyMass_nonneg (k : C ⊕ S) (y : LiveBlocks C S W)
    (hy : ∀ i, psd (y i)) : 0 ≤ discrepancyMass k y := by
  refine Finset.sum_nonneg fun x _ => ?_
  split
  · exact psd_trace_nonneg (hy x)
  · exact le_rfl

theorem discrepancyMass_le (k : C ⊕ S) (y : LiveBlocks C S W) (hy : ∀ i, psd (y i)) :
    discrepancyMass k y ≤ (∑ i, matrixTrace W (y i)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  · exact psd_trace_nonneg (hy x)

variable
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ)
    (hH : IsGKLS H) (hδ : 0 ≤ δ) {n : ℕ} (a : Fin n → Toss V s)

include hH hδ in
theorem pathRun_discrepancy_mem (c : C) (η : Label C S) (ρ : Block W) (hρ : psd ρ)
    (htrace : matrixTrace W ρ = 1) (k : C ⊕ S) :
    discrepancyMass k (pathRun g ψ s J h β H δ a (initialBlocks c η ρ)) ∈ Set.Icc (0:ℝ) 1 := by
  have hy := initialBlocks_pos c η ρ hρ
  have hp := pathRun_pos g ψ s J h β H δ hH hδ a _ hy
  have ht := (gammaWord_valid (pBall g J h β) (fun i => writeSpin i.val)
    (innerMap g ψ) s H hH δ hδ a _ hy).2
  rw [initialBlocks_trace, htrace, Complex.one_re] at ht
  exact ⟨discrepancyMass_nonneg k _ hp, (discrepancyMass_le k _ hp).trans ht⟩

end
end IsingStability.Stopped
