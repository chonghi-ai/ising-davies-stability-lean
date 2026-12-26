import RangeGeometry
import PropagationMatrix
import ObservableNorm

/-!
# From per-site strength to weighted strength

The sum is over labels. Distinct perturbations on identical supports
are included separately. The specialization to perturbation generators
uses the induced norm on the full observable algebra.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

section Strength
variable {V A : Type} [Fintype A] (P : A → V → Prop) (w : A → ℝ)

/-- Unweighted strength in the sense of the per-site hypothesis. -/
def StrengthBound (ν : ℝ) : Prop :=
  ∀ x, (∑ a, if P a x then w a else 0) ≤ ν

variable [Fintype V]

theorem weight_bound_of_card (hw : ∀ a, 0 ≤ w a) (k ν : ℝ)
    (hk : 0 ≤ k) (hcard : ∀ a, ((Finset.univ.filter (P a)).card : ℝ) ≤ k)
    (hν : StrengthBound P w ν) :
    WeightBound P w (k * ν) := by
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hν x) hk)
  rw [siteLoad, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hx : P a x
  · simpa only [ite_eq_left hx] using mul_le_mul_of_nonneg_right (hcard a) (hw a)
  · simp only [ite_eq_right hx, mul_zero, le_refl]

end Strength

variable {d L : ℕ} {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)

theorem weight_bound_of_range (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (r ν : ℝ)
    (hr : 0 ≤ r) (hP : RangeBound P r) (hν : StrengthBound P w ν) :
    WeightBound P w ((2*r+1)^d * ν) :=
  weight_bound_of_card P w hw _ ν (by positivity) (range_card_le P r hr hP) hν

theorem perturb_weight_of_range (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (r ν : ℝ) (hr : 0 ≤ r) (hP : RangeBound P r)
    (hν : StrengthBound P (perturbWeight P K) ν) :
    WeightBound P (perturbWeight P K) ((2*r+1)^d * ν) :=
  weight_bound_of_range P _ (perturbWeight_nonneg P K) r ν hr hP hν

end
end IsingStability.Stopped
