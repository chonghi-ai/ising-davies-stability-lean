import DiscrepancyMass

/-!
# From the expected mass on finite words to the continuous survivor mass

The trace over the discrepant labels is linear over the reals and
continuous in the coordinate norm. It therefore commutes with the
finite average and with the operator limit in Lemma 4.6.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter
open scoped Classical
noncomputable section

variable {C S W E V : Type} [DecidableEq C] [DecidableEq S] [Fintype C] [Fintype S] [Fintype W]

def discrepancyCLM (k : C ⊕ S) : BVec (Live C S) W →L[ℝ] ℝ where
  toFun v := ∑ x : Live C S, if k ∈ diffSites (incl x).1 (incl x).2 then
    (∑ j : W, v (x,j,j)).re else 0
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp only [Pi.add_apply, Finset.sum_add_distrib, Complex.add_re, add_zero]
  map_smul' r v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp only [Pi.smul_apply, ← Finset.smul_sum, Complex.smul_re, smul_zero]
  cont := by
    apply continuous_finsetSum
    intro x _
    by_cases he : k ∈ diffSites (incl x).1 (incl x).2
    · simp only [ite_eq_left he]
      exact Complex.continuous_re.comp (continuous_finsetSum _ (fun j _ => continuous_apply (x,j,j)))
    · simp only [ite_eq_right he]
      exact continuous_const

theorem discrepancyCLM_apply (k : C ⊕ S) (v : BVec (Live C S) W) :
    discrepancyCLM k v = discrepancyMass k (decodeB v) := rfl

variable [Fintype V] (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W))

theorem pathRun_discrepancy_mean (T : ℝ) (n : ℕ) (y : LiveBlocks C S W) (k : C ⊕ S) :
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
      discrepancyMass k (pathRun g ψ s J h β H (T/n) a y)) =
    discrepancyMass k (decodeB (meanGamma (pBall g J h β) (fun i => writeSpin i.val)
      (innerMap g ψ) s (restrictedGen H) T n (encodeB y))) := by
  let L := (discrepancyCLM k).comp (ContinuousLinearMap.apply ℝ (BVec (Live C S) W) (encodeB y))
  change _ = L (meanGamma _ _ _ _ _ _ _)
  rw [meanGamma, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  rfl

/-- The expected discrepant mass converges for every initial array,
without assuming normalization or positivity in this linear step. -/
theorem pathRun_discrepancy_limit (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i x, pBall g J h β i x ∈ s) (T : ℝ) (hT : 0 ≤ T)
    (y : LiveBlocks C S W) (k : C ⊕ S) :
    Tendsto (fun n : ℕ => ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
      discrepancyMass k (pathRun g ψ s J h β H (T/n) a y)) atTop
      (nhds (discrepancyMass k (blockFlow (killedGen (pBall g J h β)
        (fun i => writeSpin i.val) (restrictedGen H)) T y))) := by
  simp only [pathRun_discrepancy_mean g ψ s J h β H T]
  have hl := meanGamma_apply_limit (pBall g J h β) (fun i => writeSpin i.val)
    (innerMap g ψ) s (restrictedGen H) hs h1 hp T hT y
  exact (discrepancyCLM (W := W) k).continuous.continuousAt.tendsto.comp hl

end
end IsingStability.Stopped
