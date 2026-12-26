import FixedVolume
import HeatBath
import Lemma21

/-!
# The classical restriction of the reference semigroup

Identify real functions with diagonal observables. First convert the
Davies spin-flip rate to the two heat-bath writes. The generator identity
then passes term by term to the exact exponential at any real time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def heatDiag {U : Type} [DecidableEq U] (f : U → ℝ) : Block U :=
  Matrix.diagonal fun x => (f x : ℂ)

theorem heatDiag_evolve {U : Type} [Fintype U] [DecidableEq U]
    (D : EndBlock U) (Q : (U → ℝ) →L[ℝ] (U → ℝ))
    (he : ∀ f, D (heatDiag f) = heatDiag (Q f)) (t : ℝ) (f : U → ℝ) :
    EntryFlow.flow D t (heatDiag f) = heatDiag (evolveAt Q t f) := by
  have hp (n : ℕ) : (D ^ n) (heatDiag f) = heatDiag ((Q ^ n) f) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, he]
  ext i j
  have hs := EntryFlow.hasSum D t (heatDiag f) i j
  simp only [hp] at hs
  by_cases hij : i = j
  · subst j
    simp only [heatDiag, Matrix.diagonal_apply_eq] at hs ⊢
    let ev := Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (U → ℝ) f))
    have h := ev.hasSum (EntryFlow.exp_terms Q t)
    simp only [map_smul] at h
    exact hs.unique h
  · simp only [heatDiag, Matrix.diagonal_apply_ne _ hij, smul_zero] at hs ⊢
    exact hs.unique hasSum_zero

variable {d L : ℕ} (J h β : ℝ)

theorem torus_heatQ_apply (f : Spin (TorusSite d L) → ℝ) (σ : Spin (TorusSite d L)) :
    heatQ (torusProb J h β) f σ = ∑ i, isingRate β (torusLoss J h i σ) *
      (f (fullFlip i σ) - f σ) := by
  rw [heatQ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusLoss, isingRate_loss, weigh, torusProb]
  have hu : Function.update σ i (σ i) = σ := Function.update_eq_self _ _
  change _ = _ * (f (Function.update σ i (!(σ i))) - f σ)
  cases hi : σ i <;> rw [hi] at hu <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hu, smul_eq_mul] <;> ring

variable (κ : ℝ)

theorem reference_diagonal_gen (f : Spin (TorusSite d L) → ℝ) :
    observableDual (referenceGen d L J h β κ) (heatDiag f) =
      heatDiag (heatQ (torusProb J h β) f) := by
  rw [referenceGen, dual_sum, sum_at]
  ext σ τ
  rw [Matrix.sum_apply]
  by_cases he : σ = τ
  · subst τ
    simp only [heatDiag, torusSite_diagonal, Matrix.diagonal_apply_eq,
      torus_heatQ_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.real_smul]
  · simp only [heatDiag, torusSite_diagonal, Matrix.diagonal_apply_ne _ he, Finset.sum_const_zero]

theorem reference_diagonal_flow (t : ℝ) (f : Spin (TorusSite d L) → ℝ) :
    EntryFlow.flow (observableDual (referenceGen d L J h β κ)) t (heatDiag f) =
      heatDiag (evolveAt (heatQ (torusProb J h β)) t f) :=
  heatDiag_evolve _ _ (reference_diagonal_gen J h β κ) t f

end
end IsingStability.Stopped
