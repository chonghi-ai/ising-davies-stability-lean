import UniformMarkSampleGap

/-! # Exact summation of the observed disagreement probability -/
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

variable (x : A)

theorem count_gap :
    (∑ a, ∑ b, terminalMoment x (X.read μ s h1 n a b)) =
      (μ (X.gap x ∩ {ω | X.count ω = n})).toReal := by
  rw [by_values_real μ _ ((X.gap_measurable x).inter (X.measurableCount n))
    _ (X.measurableSites n)]
  apply Fintype.sum_congr
  intro a
  rw [word_gap,word,Set.inter_assoc]

theorem sum_gap :
    HasSum (fun i => ∑ a, ∑ b, terminalMoment x (X.read μ s h1 i a b)) (μ (X.gap x)).toReal := by
  let f := fun i => X.gap x ∩ {ω | X.count ω = i}
  have hh : Pairwise (Function.onFun Disjoint f) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ a b => h (Eq.trans (Eq.symm a.2) b.2)
  have he : ⋃ i, f i = X.gap x := by ext; simp [f]
  have hμ : μ (X.gap x) = ∑' i, μ (f i) :=
    (congrArg μ he.symm).trans (measure_iUnion hh fun i =>
      (X.gap_measurable x).inter (X.measurableCount i))
  rw [hμ,ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (f i))]
  have ht : ∑' i, μ (f i) ≠ ∞ := hμ ▸ measure_ne_top μ (X.gap x)
  exact (ENNReal.hasSum_toReal ht).congr_fun fun i => X.count_gap μ s h1 i x

variable {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {t : ℝ}
    (hX : X.Sample μ p depth k t)

include h1 hs hX in
theorem site :
    SiteClockWindow s p depth k x t (μ (X.gap x)).toReal :=
  ⟨X.read μ s h1,X.read_nonneg μ s h1,X.read_marginal μ s h1 hs hX,
    X.read_support μ s h1 hX,X.sum_gap μ s h1 x⟩

include h1 hs hX in
theorem window (hp : ∀ i σ, p i σ ∈ s) :
    Window p depth k x t (μ (X.gap x)).toReal :=
  site_to_window s h1 hs p hp depth k x t _ (X.site μ s h1 hs x hX)

end Observer

end UniformMark
end
end IsingStability.Stopped
