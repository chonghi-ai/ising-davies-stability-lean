import ClockLawWord

/-!
# Conditional disagreement from joint terminal masses

The conditional law only matters for words of positive probability.
On zero-mass words take the periodic outcome, which is always a lawful
history. In particular there is no restriction to positive times.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} (x : A)

def terminalEvent (U : Bool → Spin A) : ℝ := eventFlag (U true x ≠ U false x)

theorem terminalEvent_bounds (U : Bool → Spin A) : terminalEvent x U ∈ Set.Icc (0:ℝ) 1 := by
  unfold terminalEvent eventFlag
  split <;> simp

variable [Fintype A] [DecidableEq A]

def terminalMoment (q : (Bool → Spin A) → ℝ) : ℝ := ∑ U, q U * terminalEvent x U

def terminalRatio (q : (Bool → Spin A) → ℝ) (V : Bool → Spin A) : ℝ :=
  if (∑ U, q U) = 0 then terminalEvent x V else terminalMoment x q / ∑ U, q U

theorem terminalMoment_bounds (q : (Bool → Spin A) → ℝ) (hq : ∀ U, 0 ≤ q U) :
    0 ≤ terminalMoment x q ∧ terminalMoment x q ≤ ∑ U, q U := by
  constructor
  · exact Finset.sum_nonneg fun U _ => mul_nonneg (hq U) (terminalEvent_bounds x U).1
  · exact Finset.sum_le_sum fun U _ => mul_le_of_le_one_right (hq U) (terminalEvent_bounds x U).2

theorem terminalRatio_eq (q : (Bool → Spin A) → ℝ) (hq : ∀ U, 0 ≤ q U) (V : Bool → Spin A) :
    (∑ U, q U) * terminalRatio x q V = terminalMoment x q := by
  unfold terminalRatio
  split
  · rename_i h
    have ⟨hl,hu⟩ := terminalMoment_bounds x q hq
    rw [h,zero_mul]
    exact le_antisymm hl (hu.trans_eq h)
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem terminalRatio_bounds (q : (Bool → Spin A) → ℝ) (hq : ∀ U, 0 ≤ q U) (V : Bool → Spin A) :
    terminalRatio x q V ∈ Set.Icc (0:ℝ) 1 := by
  unfold terminalRatio
  split
  · exact terminalEvent_bounds x V
  rename_i h
  obtain ⟨hl,hu⟩ := terminalMoment_bounds x q hq
  have hp := lt_of_le_of_ne (hl.trans hu) (Ne.symm h)
  exact ⟨div_nonneg hl hp.le, (div_le_one hp).mpr hu⟩

theorem terminalRatio_forced (q : (Bool → Spin A) → ℝ) (hq : ∀ U, 0 ≤ q U) (V : Bool → Spin A)
    (r : ℝ) (hV : terminalEvent x V = r) (hf : ∀ U, 0 < q U → terminalEvent x U = r) :
    terminalRatio x q V = r := by
  by_cases h : (∑ U, q U) = 0
  · simp only [terminalRatio,h,↓reduceIte,hV]
  apply mul_left_cancel₀ h
  rw [terminalRatio_eq x q hq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U _
  rcases (hq U).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [hf U h]

end
end IsingStability.Stopped

