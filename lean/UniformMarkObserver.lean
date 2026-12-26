import UniformMarkInput

/-! # What is read on the probability space of an external process -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable {Ω A : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- An observation of a finite time window. Outside the event count = n,
the n-coordinate arrays may be filled with arbitrary measurable values. -/
structure Observer (Ω A : Type) [MeasurableSpace Ω] where
  count : Ω → ℕ
  sites : ∀ n : ℕ, Ω → Fin n → A
  marks : ∀ n : ℕ, Ω → Fin n → Mark
  ends : Ω → Bool → Spin A
  measurableCount : ∀ n, MeasurableSet {ω | count ω = n}
  measurableSites : ∀ n u, MeasurableSet {ω | sites n ω = u}
  measurableMarks : ∀ n, Measurable (marks n)
  measurableEnds : ∀ U, MeasurableSet {ω | ends ω = U}

theorem by_values {Y : Type} [Fintype Y] (E : Set Ω) (he : MeasurableSet E)
    (f : Ω → Y) (hf : ∀ y, MeasurableSet {ω | f ω = y}) :
    μ E = ∑ y, μ (E ∩ {ω | f ω = y}) := by
  let g := fun y => E ∩ {ω | f ω = y}
  have h : Pairwise (Function.onFun Disjoint g) := by
    intro i j hn
    exact Set.disjoint_left.mpr fun _ a b => hn (Eq.trans (Eq.symm a.2) b.2)
  have e : ⋃ y, g y = E := by ext; simp [g]
  exact (congrArg μ e.symm).trans ((measure_iUnion h fun i => he.inter (hf i)).trans (tsum_fintype _))

theorem by_values_real [IsProbabilityMeasure μ] {Y : Type} [Fintype Y]
    (E : Set Ω) (he : MeasurableSet E) (f : Ω → Y) (hf : ∀ y, MeasurableSet {ω | f ω = y}) :
    (μ E).toReal = ∑ y, (μ (E ∩ {ω | f ω = y})).toReal := by
  rw [by_values μ E he f hf,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]

namespace Observer

variable (X : Observer Ω A) (s : Finset ℝ) (h1 : 1 ∈ s)
    (n : ℕ) (u : Fin n → A) (m : Fin n → ↥s) (U : Bool → Spin A)

def word : Set Ω := {ω | X.count ω = n} ∩ {ω | X.sites n ω = u}

def marked : Set Ω := X.word n u ∩ {ω | bins s h1 (X.marks n ω) = m}

def read : ClockJoint A s :=
  fun l a b W => (μ (X.marked s h1 l a b ∩ {ω | X.ends ω = W})).toReal

def gap (x : A) : Set Ω := {ω | X.ends ω true x ≠ X.ends ω false x}

theorem word_measurable : MeasurableSet (X.word n u) :=
  (X.measurableCount n).inter (X.measurableSites n u)

theorem marked_measurable : MeasurableSet (X.marked s h1 n u m) :=
  (X.word_measurable n u).inter (X.measurableMarks n (bins_measurable s h1 m))

variable [Fintype A]

theorem gap_measurable (x : A) : MeasurableSet (X.gap x) := by
  have he : X.gap x = ⋃ U : Bool → Spin A, {ω | X.ends ω = U} ∩
      { _ω : Ω | U true x ≠ U false x} := by
    ext ω
    simp [gap]
  rw [he]
  apply MeasurableSet.iUnion
  intro W
  apply (X.measurableEnds W).inter
  by_cases h : W true x ≠ W false x <;> simp [h]

end Observer

end UniformMark
end
end IsingStability.Stopped
