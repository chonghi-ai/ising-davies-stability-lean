import TimeDichotomy

/-!
# A doubled coefficient from a smaller comparison budget

Halving the auxiliary budget subtracts exactly one from the integer slope.
The endpoint suggested by the slope at budget one is then strictly inside
the admissible interval at budget one half. The final stability property
still quantifies over all positive budgets.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter
noncomputable section

theorem half_budget_slope (d : ℕ) :
    shortSlope d 1 = shortSlope d (1/2) + 1 := by
  have he : reducedRate d 1 = reducedRate d (1/2) + 1 := by
    unfold reducedRate
    ring
  have hp := reducedRate_nonneg d (1/2) (by norm_num)
  unfold shortSlope
  rw [he, show 2 * (d:ℝ) * Real.exp 2 + (reducedRate d (1/2) + 1) + 4 =
    2 * (d:ℝ) * Real.exp 2 + reducedRate d (1/2) + 4 + 1 by ring]
  exact Nat.ceil_add_one (by positivity)

theorem doubled_gap_eq (d : ℕ) :
    2 * gapConstant d = Real.log 2 / (2 * (shortSlope d 1 : ℝ) * (d:ℝ)) := by
  unfold gapConstant
  rw [show 4 * (shortSlope d 1 : ℝ) * (d:ℝ) = 2 * (2 * (shortSlope d 1 : ℝ) * (d:ℝ)) by ring,
    ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem doubled_gap_valid {d : ℕ} (hd : 0 < d) :
    0 < 2 * gapConstant d ∧
      2 * (shortSlope d (1/2) : ℝ) * (d:ℝ) * (2 * gapConstant d) < Real.log 2 := by
  have hp := (gap_constant_valid hd).1
  have hs : (shortSlope d (1/2) : ℝ) < shortSlope d 1 := by
    rw [half_budget_slope, Nat.cast_add, Nat.cast_one]
    linarith
  have hpos : 0 < (shortSlope d 1 : ℝ) := (Nat.cast_nonneg _).trans_lt hs
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨by positivity, ?_⟩
  rw [doubled_gap_eq, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (Real.log 2)]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (by norm_num)) (by positivity)) hl

theorem short_slope_two : shortSlope 2 1 = 86 := by
  have he := Real.exp_bound (x := 1) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hlo : (2.71:ℝ) ≤ Real.exp 1 := by linarith
  have hhi : Real.exp 1 ≤ (2.72:ℝ) := by linarith
  unfold shortSlope
  apply (Nat.ceil_eq_iff (by decide : (86:ℕ) ≠ 0)).mpr
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  norm_num [reducedRate]
  constructor
  · linarith [mul_self_le_mul_self (by norm_num) hlo]
  · linarith [mul_self_le_mul_self (Real.exp_pos _).le hhi]

theorem doubled_gap_two : 2 * gapConstant 2 = Real.log 2 / 344 := by
  rw [doubled_gap_eq, short_slope_two]
  norm_num

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
include hd hJ hβ hk

theorem doubled_sparse_quantum_iff :
    (∃ᶠ b in atTop, timeRatio (gibbsHalfTime d J h β κ) b ≤ 2 * gapConstant d) ↔
      StableForAllBudgets d J h β κ := by
  obtain ⟨hr,hm⟩ := doubled_gap_valid hd
  exact sparse_quantum_iff hd J h β κ hJ hβ hk (1/2) (by norm_num) _ hr hm

theorem doubled_sparse_classical_iff :
    (∃ᶠ b in atTop, timeRatio (classicalQuarterTime d J h β) b ≤ 2 * gapConstant d) ↔
      StableForAllBudgets d J h β κ := by
  obtain ⟨hr,hm⟩ := doubled_gap_valid hd
  exact sparse_classical_iff hd J h β κ hJ hβ hk (1/2) (by norm_num) _ hr hm

theorem doubled_dimension_alternative :
    (StableForAllBudgets d J h β κ ∧
      HasLogTime d (gibbsHalfTime d J h β κ) ∧ HasLogTime d (classicalQuarterTime d J h β)) ∨
    (¬ StableForAllBudgets d J h β κ ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      2 * gapConstant d * b / Real.log b < classicalQuarterTime d J h β b ∧
      classicalQuarterTime d J h β b ≤ gibbsHalfTime d J h β κ b) := by
  by_cases hs : StableForAllBudgets d J h β κ
  · exact .inl ⟨hs,(log_mixing_iff_stable hd J h β κ hJ hβ hk).mpr hs,
      (classical_log_iff_stable hd J h β κ hJ hβ hk).mpr hs⟩
  have hf := not_frequently.mp (mt (doubled_sparse_classical_iff hd J h β κ hJ hβ hk).mp hs)
  obtain ⟨B,hB⟩ := eventually_atTop.mp hf
  refine .inr ⟨hs,max B 3,le_max_right _ _,?_⟩
  intro b hb
  have hl := (le_max_right B 3).trans hb
  exact ⟨(lower_time_iff _ _ _ hl).mpr (lt_of_not_ge (hB b ((le_max_left _ _).trans hb))),
    classical_time_le_gibbs d b hl J h β κ hJ hβ hk⟩

end
end IsingStability.Stopped
