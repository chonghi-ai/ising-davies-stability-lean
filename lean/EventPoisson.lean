import EventWindow

/-! # Exact raw marked Poisson rectangles on arbitrary disjoint time intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}

open ClockPast UniformMark MeasureTheory
open scoped ENNReal
variable {J h β : ℝ} {I : Type} [Fintype I] {a b : I → Span} {r : I → ℕ}

namespace Schedule
variable (S : Schedule d J h β) {N : I → ℕ}

/-- Every occurrence consumes its own independent tape entry. Conditioning on
the initial per-site counts fixes the shifted keys, without requiring the
counts to be independent of the binned words. -/
theorem raw_poisson (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (r : I → ℕ) (u : ∀ i, Fin (N i) → ClockCube d (r i)) (E : ∀ i, Fin (N i) → Set Mark)
    (hE : ∀ i j, MeasurableSet (E i j)) :
    MeasurableSet (S.intervalBoxes r a b u E) ∧
      common d (S.intervalBoxes r a b u E) =
        ∏ i, ENNReal.ofReal (orderedClockMass (ClockCube d (r i)) ((b i).val-(a i).val) (N i)) *
          ∏ j, unitLaw (E i j) := by
  classical
  let B := clockBins d J h β
  let M (i : I) := Fin (N i) → ↥B
  let w (m : ∀ i, M i) (i : I) : Record d J h β (r i) := ⟨N i,u i,m i⟩
  let A (m : ∀ i, M i) := S.fixedRaw (r := r) a b (w m) E
  have hm (m : ∀ i, M i) : MeasurableSet (A m) := (S.fixedRaw_mass hd hab hs (w m) E hE).1
  have ds : Pairwise (Function.onFun Disjoint A) := by
    intro m k hmk
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    apply hmk
    funext i
    have he : w m i = w k i := Eq.trans (Eq.symm (h₁.1 i)) (h₂.1 i)
    simpa [w] using he
  let p (i : I) := ENNReal.ofReal (orderedClockMass (ClockCube d (r i)) ((b i).val-(a i).val) (N i))
  let q (i : I) (m : M i) :=
    ENNReal.ofReal (cellProduct B m) * ∏ j, unitLaw (redraw B (clockBins_bounds d J h β)
      (m j) ⁻¹' E i j)
  have hsumming (i : I) : (∑ m : M i, q i m) = ∏ j, unitLaw (E i j) :=
    mix_cells B (heatThresholds_one _) (clockBins_bounds d J h β) (E i) (hE i)
  have ha (m : ∀ i, M i) : common d (A m) = ∏ i, p i * q i (m i) := by
    refine (S.fixedRaw_mass hd hab hs (w m) E hE).2.trans ?_
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have ht := sub_nonneg.mpr (show (a i).val ≤ (b i).val from hab i)
    dsimp only [w,q,p,clockRecordWeight]
    rw [ENNReal.ofReal_mul (by unfold orderedClockMass; positivity),mul_assoc]
  rw [S.intervalBoxes_split]
  refine ⟨MeasurableSet.iUnion hm,?_⟩
  rw [measure_iUnion ds hm,tsum_fintype]
  change (∑ m : ∀ i, M i, common d (A m)) = ∏ i, p i * ∏ j, unitLaw (E i j)
  simp_rw [ha,← hsumming,Finset.mul_sum]
  rw [Fintype.prod_sum]

end Schedule

end ClockGrid
end
end IsingStability.Stopped

