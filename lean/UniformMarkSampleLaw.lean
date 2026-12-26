import UniformMarkObserver

/-! # Observed word laws from site symmetry and independent mark rectangles -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


namespace Observer

variable {Ω A : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype A] [DecidableEq A] (X : Observer Ω A) (s : Finset ℝ) (h1 : 1 ∈ s)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (u : Fin n → A) (m : Fin n → ↥s)

/-- Only the clock and update data are specified. No formula for any spin marginal is assumed. -/
structure Sample (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (t : ℝ) : Prop where
  order : ExchangeableClockLaw t (fun i a => (μ (X.word i a)).toReal)
  independent : ∀ i a (E : Fin i → Set Mark), (∀ j, MeasurableSet (E j)) →
    μ (X.word i a ∩ {ω | X.marks i ω ∈ Set.univ.pi E}) =
      μ (X.word i a) * ∏ j, unitLaw (E j)
  legal : ∀ᵐ ω ∂μ, rawHistory p depth k (X.sites (X.count ω) ω)
    (fun i => (X.marks (X.count ω) ω i).val) (X.ends ω)

variable {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {t : ℝ}
    (hX : X.Sample μ p depth k t)

omit [IsProbabilityMeasure μ] [Fintype A] [DecidableEq A] in
theorem read_nonneg : ∀ i a b W, 0 ≤ X.read μ s h1 i a b W :=
  fun _ _ _ _ => ENNReal.toReal_nonneg

omit [IsProbabilityMeasure μ] in
include hX hs in
theorem marked_mass :
    (μ (X.marked s h1 n u m)).toReal = orderedClockMass A t n * cellProduct s m := by
  let E (i : Fin n) := {v | bin s h1 v = m i}
  have e : X.marked s h1 n u m = X.word n u ∩ {ω | X.marks n ω ∈ Set.univ.pi E} := by
    unfold marked
    have b : {v | bins s h1 v = m} = Set.univ.pi E := bins_eq_pi _ _ _
    rw [← b]
    rfl
  have b := law_bins s h1 hs m
  rw [bins_eq_pi,law,Measure.pi_pi] at b
  rw [e,hX.independent n u E (fun i => bin_measurable s h1 (m i)),b,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (product_nonneg s hs m)]
  exact congrArg (· * cellProduct s m) ((exchangeableClock_iff t _).mp hX.order n u)

include hX hs in
theorem read_marginal : ClockMarginals s t (X.read μ s h1) := by
  apply (clockMarginals_iff _ _ _).mpr
  intro i a b
  unfold read
  rw [← by_values_real μ _ (X.marked_measurable s h1 i a b) _ X.measurableEnds]
  exact X.marked_mass μ s h1 hs _ _ _ hX

end Observer

end UniformMark
end
end IsingStability.Stopped
