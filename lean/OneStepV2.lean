import OneStepHalf

/-!
# The large-volume half estimate with the original ceiling and threshold
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

def originalSlope (d : ℕ) (κ H : ℝ) : ℕ :=
  ⌈max (8 * Real.exp 1 * d + 2) (3 * (2 * (d : ℝ) + propRate d κ H + 1))⌉₊

theorem original_radius (d R : ℕ) (κ H T : ℝ) (hd : 0 < d) (hk : 0 ≤ κ)
    (hH : 0 ≤ H) (hT : 1 ≤ T) (hr : (R : ℝ) = originalSlope d κ H * T) :
    4 ≤ R ∧ (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ) := by
  have hs : 3 * (2 * (d : ℝ) + propRate d κ H + 1) ≤ (originalSlope d κ H : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hp : 4 ≤ (originalSlope d κ H : ℝ) := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [propRate_pos d κ H hk hH]
  constructor
  · have h : 4 ≤ (R : ℝ) := by rw [hr]; nlinarith
    exact_mod_cast h
  · rw [hr]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hT)
    linarith [reduced_slope_lt d H hd hH, reducedRate_lt d κ H hk]

theorem one_step_half_v2 {d L b : ℕ} (hd : 0 < d) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 1 ≤ T)
    (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
    (H : ℝ) (hH : 0 < H) (hload : WeightBound P (perturbWeight P K) H)
    (hr : (R : ℝ) = originalSlope d κ H * T)
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + 6 * Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4)
    (hε : ε ≤ min 1 (1 / (4 * H * (boxVol d R + 1) * expBudget (propRate d κ H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O := by
  obtain ⟨h4,hs⟩ := original_radius d R κ H T hd hk hH.le hT hr
  obtain ⟨he1,het⟩ := le_min_iff.mp hε
  refine one_step_half hd R h4 hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH.le hload hs ?_ (het.trans (one_step_threshold_lt d R κ H _ T hk hH
      (dephasingRate_pos d J h β κ hk) (zero_lt_one.trans_le hT)).le)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (boxVol_pos d R).le) htest
  linarith only [Real.exp_pos (-T)]

end
end IsingStability.Stopped
