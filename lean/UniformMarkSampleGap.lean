import UniformMarkSampleLaw

/-! # Lawful histories and measured disagreement without conditioning on positive events -/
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

omit [IsProbabilityMeasure μ] in
theorem read_support {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {t : ℝ}
    (hX : X.Sample μ p depth k t) :
    ClockSupport s p depth k (X.read μ s h1) := by
  intro i a b W h
  have e : ∃ ω, ω ∈ X.marked s h1 i a b ∩ {ω | X.ends ω = W} ∧
      rawHistory p depth k (X.sites (X.count ω) ω)
        (fun j => (X.marks (X.count ω) ω j).val) (X.ends ω) := by
    by_contra! he
    have hh := measure_mono_null
      (s := X.marked s h1 i a b ∩ {ω | X.ends ω = W}) (fun ω hw => he ω hw) (ae_iff.mp hX.legal)
    simp [read,hh] at h
  obtain ⟨ω,⟨⟨⟨hi,ha⟩,hb⟩,hW⟩,hl⟩ := e
  change X.count ω = i at hi
  change X.sites i ω = a at ha
  change bins s h1 (X.marks i ω) = b at hb
  change X.ends ω = W at hW
  subst i a b W
  exact ⟨_,fun j => bin_cell s h1 (X.marks (X.count ω) ω j),hl⟩

variable (x : A)

theorem read_gap :
    terminalMoment x (X.read μ s h1 n u m) =
      (μ (X.marked s h1 n u m ∩ X.gap x)).toReal := by
  rw [by_values_real μ _ ((X.marked_measurable s h1 n u m).inter (X.gap_measurable x))
    _ X.measurableEnds]
  apply Fintype.sum_congr
  intro W
  by_cases h : W true x ≠ W false x
  · have he : (X.marked s h1 n u m ∩ X.gap x) ∩ {ω | X.ends ω = W} =
        X.marked s h1 n u m ∩ {ω | X.ends ω = W} := by
      ext ω
      by_cases hw : X.ends ω = W <;> simp [gap,hw,h]
    simp [read,he,terminalEvent,eventFlag,h]
  · have he : (X.marked s h1 n u m ∩ X.gap x) ∩ {ω | X.ends ω = W} = ∅ := by
      ext ω
      by_cases hw : X.ends ω = W <;> simp [gap,hw,h]
    simp [he,terminalEvent,eventFlag,h]

theorem word_gap :
    (∑ b, terminalMoment x (X.read μ s h1 n u b)) = (μ (X.gap x ∩ X.word n u)).toReal := by
  rw [by_values_real μ _ ((X.gap_measurable x).inter (X.word_measurable n u))
    (fun ω => bins s h1 (X.marks n ω)) (fun b => X.measurableMarks n (bins_measurable s h1 b))]
  apply Fintype.sum_congr
  intro b
  rw [read_gap,marked,Set.inter_comm _ (X.gap x),Set.inter_assoc]

end Observer

end UniformMark
end
end IsingStability.Stopped
