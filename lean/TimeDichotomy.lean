import SparseUpgrade

/-!
# A dimension-only alternative for mixing times

Use one auxiliary budget equal to one and half of the sufficient
coefficient. Failure of stability forces a lower bound on every
sufficiently large torus, for the two time conventions simultaneously.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def gapConstant (d : ℕ) : ℝ := Real.log 2 / (4 * (shortSlope d 1 : ℝ) * (d:ℝ))

theorem gap_constant_valid {d : ℕ} (hd : 0 < d) :
    0 < gapConstant d ∧ 2 * (shortSlope d 1 : ℝ) * (d:ℝ) * gapConstant d < Real.log 2 := by
  have hs : 0 < shortSlope d 1 := (by decide : 0 < 4).trans_le (short_slope_ge d 1 zero_le_one)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold gapConstant
  refine ⟨by positivity, ?_⟩
  have he : 2 * (shortSlope d 1 : ℝ) * (d:ℝ) *
      (Real.log 2 / (4 * (shortSlope d 1 : ℝ) * (d:ℝ))) = Real.log 2 / 2 := by
    field_simp
    norm_num
  rw [he]
  exact half_lt_self hlog

theorem lower_time_iff (τ : ℕ → ℝ) (r : ℝ) (b : ℕ) (hb : 3 ≤ b) :
    r * (b:ℝ) / Real.log (b:ℝ) < τ b ↔ r < timeRatio τ b := by
  have h : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  rw [timeRatio, lt_div_iff₀ (zero_lt_one.trans h), div_lt_iff₀ (Real.log_pos h)]

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
include hd hJ hβ hk

theorem dimension_only_alternative :
    (StableForAllBudgets d J h β κ ∧
      HasLogTime d (gibbsHalfTime d J h β κ) ∧ HasLogTime d (classicalQuarterTime d J h β)) ∨
    (¬ StableForAllBudgets d J h β κ ∧ ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      gapConstant d * b / Real.log b < classicalQuarterTime d J h β b ∧
      classicalQuarterTime d J h β b ≤ gibbsHalfTime d J h β κ b) := by
  obtain ⟨hr,hm⟩ := gap_constant_valid hd
  rcases mixing_time_dichotomy hd J h β κ hJ hβ hk 1 zero_lt_one _ hr hm with
    ⟨hs,hq,hc,_⟩ | ⟨hs,hf⟩
  · exact .inl ⟨hs,hq,hc⟩
  obtain ⟨m,hlarge⟩ := eventually_atTop.mp hf
  refine .inr ⟨hs,max m 3,le_max_right _ _,?_⟩
  intro b hb
  have hl := (le_max_right m 3).trans hb
  exact ⟨(lower_time_iff _ _ _ hl).mpr (hlarge b ((le_max_left _ _).trans hb)).2,
    classical_time_le_gibbs d b hl J h β κ hJ hβ hk⟩

theorem one_subsequence_iff :
    (∀ B : ℕ, ∃ b : ℕ, B ≤ b ∧ 3 ≤ b ∧
      classicalQuarterTime d J h β b ≤ gapConstant d * b / Real.log b) ↔
    StableForAllBudgets d J h β κ := by
  obtain ⟨hr,hm⟩ := gap_constant_valid hd
  rw [← sparse_classical_iff hd J h β κ hJ hβ hk 1 zero_lt_one _ hr hm, frequently_atTop]
  constructor
  · intro h B
    obtain ⟨b,hb,hl,ht⟩ := h B
    exact ⟨b,hb,le_of_not_gt fun he => (not_lt_of_ge ht) ((lower_time_iff _ _ _ hl).mpr he)⟩
  · intro h B
    obtain ⟨b,hb,ht⟩ := h (max B 3)
    have hl := (le_max_right B 3).trans hb
    exact ⟨b,(le_max_left _ _).trans hb,hl,le_of_not_gt fun he =>
      (not_lt_of_ge ht) ((lower_time_iff _ _ _ hl).mp he)⟩

end
end IsingStability.Stopped
