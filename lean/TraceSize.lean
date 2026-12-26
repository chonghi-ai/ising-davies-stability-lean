import SignedWitness

/-! # Unit-ball conventions for trace and diamond norms -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


variable {V : Type} [Fintype V] [DecidableEq V] (D : EndBlock V)

/-- Trace norm operator size on the whole matrix space, including all spectators. -/
def traceBall (D : EndBlock V) : Set ℝ :=
  {x | ∃ M : Block V, traceNorm M ≤ 1 ∧ traceNorm (D M) = x}

def traceSize (D : EndBlock V) : ℝ := sSup (traceBall D)

/-- All finite ancillary spaces. No restriction to Hermitian inputs. -/
def diamondBall (D : EndBlock V) : Set ℝ :=
  {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (M : Block (A × V)),
    traceNorm M ≤ 1 ∧ traceNorm (amp A D M) = x}

def diamondSize (D : EndBlock V) : ℝ := sSup (diamondBall D)

theorem traceBall_zero : 0 ∈ traceBall D :=
  ⟨0,by rw [traceNorm_zero]; norm_num,by rw [map_zero,traceNorm_zero]⟩

theorem traceSize_nonneg : 0 ≤ traceSize D := by
  by_cases h : BddAbove (traceBall D)
  · exact le_csSup h (traceBall_zero D)
  rw [traceSize,Real.sSup_of_not_bddAbove h]

theorem traceSize_le (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ M, traceNorm (D M) ≤ b * traceNorm M) : traceSize D ≤ b := by
  refine csSup_le ⟨_,traceBall_zero D⟩ ?_
  rintro _ ⟨M,hm,rfl⟩
  exact (h M).trans (mul_le_of_le_one_right hb hm)

theorem traceSize_gkls (hg : IsGKLS D) : traceSize D ≤ inducedNorm (observableDual D) := by
  apply traceSize_le D _ (inducedNorm_nonneg _)
  intro M
  apply traceNorm_le
  intro O hO
  rw [observableDual_trace D hg]
  exact (traceNorm_test_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((inducedNorm_bound _ O).trans (mul_le_of_le_one_right (inducedNorm_nonneg _) hO))
    (traceNorm_nonneg M))

theorem diamondSize_le (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × V)),
      traceNorm (amp A D M) ≤ b * traceNorm M) : diamondSize D ≤ b := by
  let M : Block (Unit × V) := 0
  refine csSup_le ⟨_,Unit,inferInstance,inferInstance,M,
    (traceNorm_zero _).trans_le zero_le_one,rfl⟩ ?_
  rintro _ ⟨A,hi,hj,Y,hy,rfl⟩
  exact (h A Y).trans (mul_le_of_le_one_right hb hy)

end
end IsingStability.Stopped
