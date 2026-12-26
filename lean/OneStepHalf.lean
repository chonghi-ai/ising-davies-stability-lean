import OneStep
import BudgetOrder
import DampedBudget

/-!
# A large-volume half contraction at the reduced radius

The classical and dephasing coefficients multiply complementary
components of the initial oscillation. Their maximum suffices.
The resulting threshold is compared before capping both choices
at one. No small-volume estimate is used here.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem one_step_budget_pos (d R : ℕ) (α m T : ℝ) (ha : 0 < α) (hm : 0 < m) (hT : 0 < T) :
    0 < boxVol d R * expBudget m T + dampedBudget α m T := by
  have hp : 0 < expBudget m T :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hm hT))) hm
  exact add_pos_of_pos_of_nonneg (mul_pos (boxVol_pos d R) hp)
    (dampedBudget_nonneg α m T ha hm hT.le)

theorem one_step_threshold_pos (d R : ℕ) (H α T : ℝ) (hH : 0 < H) (ha : 0 < α) (hT : 0 < T) :
    0 < 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget α (reducedRate d H) T)) :=
  one_div_pos.mpr (mul_pos (by positivity)
    (one_step_budget_pos d R α _ T ha (reducedRate_pos d H hH.le) hT))

/-- Strict improvement at fixed volume and time for the uncapped thresholds. -/
theorem one_step_threshold_lt (d R : ℕ) (κ H α T : ℝ) (hk : 0 ≤ κ) (hH : 0 < H)
    (ha : 0 < α) (hT : 0 < T) :
    1 / (4 * H * (boxVol d R + 1) * expBudget (propRate d κ H) T) <
      1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
        dampedBudget α (reducedRate d H) T)) := by
  have hm := reducedRate_pos d H hH.le
  have he := expBudget_lt _ _ T hm (reducedRate_lt d κ H hk) hT
  apply one_div_lt_one_div_of_lt (mul_pos (by positivity) (one_step_budget_pos d R α _ T ha hm hT))
  rw [mul_assoc (4 * H), add_mul, one_mul]
  exact mul_lt_mul_of_pos_left (add_lt_add (mul_lt_mul_of_pos_left he (boxVol_pos d R))
    ((dampedBudget_lt α _ T ha hm hT).trans he)) (by positivity)

/-- Multiplying out the reduced threshold charges at most a quarter.
At zero total weight, the same estimate holds for any amplitude. -/
theorem one_step_perturb_quarter (d R : ℕ) (H α T ε : ℝ) (hH : 0 ≤ H) (ha : 0 < α)
    (hT : 0 < T)
    (hε : H = 0 ∨ ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget α (reducedRate d H) T))) :
    ε * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget α (reducedRate d H) T) ≤ 1/4 := by
  rcases hH.eq_or_lt with hz | hp
  · rw [← hz, mul_zero, zero_mul]
    norm_num
  have he := (le_div_iff₀ (mul_pos (by positivity)
    (one_step_budget_pos d R α _ T ha (reducedRate_pos d H hH) hT))).mp (hε.resolve_left hp.ne')
  linarith only [he]

theorem reduced_max_path_bound (d R : ℕ) (H T u α : ℝ) (hH : 0 ≤ H) (hT : 1 ≤ T)
    (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ)) :
    max (boxVol d (R-2) * (u + speedTheta d (halfLayer R) T))
      ((boxVol d R + 1) * Real.exp (-α*T)) +
      boxVol d R * Real.exp (reducedRate d H*T) * speedTheta d (R-1) T ≤
    max (boxVol d (R-2) * u) ((boxVol d R + 1) * Real.exp (-α*T)) +
      boxVol d R * Real.exp (-T) := by
  rw [← max_add_add_right, ← max_add_add_right]
  apply max_le_max (reduced_core_path_bound d R H T u hH hT hshort)
  apply add_le_add le_rfl
  have ht := zero_le_one.trans hT
  have hp := (speedTerm_nonneg d (halfLayer R) T ht).trans (speedTerm_le_theta d _ T ht)
  have hz := reduced_core_path_bound d R H T 0 hH hT hshort
  rw [zero_add, mul_zero, zero_add] at hz
  exact (le_add_of_nonneg_left (mul_nonneg (boxVol_pos d _).le hp)).trans hz

theorem reduced_max_test_of_sum (d R : ℕ) (T u α : ℝ) (hu : 0 ≤ u)
    (htest : boxVol d R * (u + Real.exp (-T) + 2 * Real.exp (-α*T)) ≤ 1/4) :
    max (boxVol d (R-2) * u) ((boxVol d R + 1) * Real.exp (-α*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4 := by
  have hw := mul_le_mul_of_nonneg_right (boxVol_mono d (Nat.sub_le R 2)) hu
  have hz := mul_le_mul_of_nonneg_right (boxVol_one_le d R) (Real.exp_pos (-α*T)).le
  rw [← max_add_add_right]
  exact max_le (by linarith only [htest,hw,hz,Real.exp_pos (-α*T)])
    (by linarith only [htest,hz,mul_nonneg (boxVol_pos d R).le hu])

variable {d L b : ℕ} (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
  (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
  (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 1 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)
  (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ))

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload hshort

/-- The sharper test. Zero total weight permits any amplitude in [0,1]. -/
theorem one_step_half_of_budget
    (htest : max (boxVol d (R-2) * uTorus d b (by omega) J h β T)
      ((boxVol d R + 1) * Real.exp (-dephasingRate d J h β κ*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4)
    (hε : H = 0 ∨ ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O := by
  have hc := one_step_box hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T
    (zero_le_one.trans hT) O hO H hH hload
  have hp := (reduced_max_path_bound d R H T _ _ hH hT hshort).trans htest
  have hq := one_step_perturb_quarter d R H _ T ε hH (dephasingRate_pos d J h β κ hk)
    (zero_lt_one.trans_le hT) hε
  exact hc.trans (mul_le_mul_of_nonneg_right ((add_le_add hp hq).trans (by norm_num))
    (totalQ_nonneg O))

theorem one_step_half_max
    (htest : max (boxVol d (R-2) * uTorus d b (by omega) J h β T)
      ((boxVol d R + 1) * Real.exp (-dephasingRate d J h β κ*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4)
    (hε : ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O :=
  one_step_half_of_budget hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH hload hshort htest (.inr hε)

/-- The sum test at the short radius also suffices. -/
theorem one_step_half
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4)
    (hε : ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O :=
  one_step_half_max hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH hload hshort (reduced_max_test_of_sum d R T _ _
      (uTorus_mem d b (by omega) J h β T hJ hβ (zero_le_one.trans hT)).1 htest) hε

end
end IsingStability.Stopped
