import UniformMixing
import OneStepV2

/-!
# Theorem 5.1, the finite-size criterion

Both tests below conclude the uniform bound for all L ≥ 3 and the
explicit threshold and rate for L ≥ 2R + 3. The time can be real whenever
the displayed radius conditions hold. The classical input is the
actual comparison-torus quantity, with no additional mixing assumption.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

def originalThreshold (d R : ℕ) (κ H T : ℝ) : ℝ :=
  min 1 (1 / (4 * H * (boxVol d R + 1) * expBudget (propRate d κ H) T))

def reducedThreshold (d R : ℕ) (J h β κ H T : ℝ) : ℝ :=
  min 1 (1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
    dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T)))

theorem original_threshold_pos (d R : ℕ) (κ H T : ℝ) (hk : 0 ≤ κ) (hH : 0 < H) (hT : 0 < T) :
    0 < originalThreshold d R κ H T := by
  have hm := propRate_pos d κ H hk hH.le
  have hv := boxVol_pos d R
  have hb : 0 < expBudget (propRate d κ H) T :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hm hT))) hm
  exact lt_min zero_lt_one (one_div_pos.mpr (by positivity))

variable {d b : ℕ} (hd : 0 < d) (R : ℕ) (hb : 2*R+3 ≤ b) (J h β κ : ℝ)
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (T : ℝ) (hT : 1 ≤ T) (H : ℝ) (hH : 0 < H)

include hd hb hJ hβ hk hH

include hT in
theorem finite_size_criterion
    (hr : (R : ℝ) = originalSlope d κ H * T)
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + 6 * Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4) :
    CriterionConclusion d R J h β κ H T (originalThreshold d R κ H T) := by
  have ht := zero_lt_one.trans_le hT
  refine criterion_of_large d R J h β κ hJ hβ hk H hH T ht _
    (original_threshold_pos d R κ H T hk hH ht) ?_
  intro L hl ε he he' A inst P K dec hK hload
  exact mixing_from_Q_half _ (familyGen_gkls J h β κ ε P K _ hk he hK) T ht
    fun O hO => one_step_half_v2 hd R hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO
      H hH hload hr htest he'

include hT in
theorem finite_size_criterion_max (hr : 4 ≤ R)
    (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ))
    (htest : max (boxVol d (R-2) * uTorus d b (by omega) J h β T)
      ((boxVol d R + 1) * Real.exp (-dephasingRate d J h β κ*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4) :
    CriterionConclusion d R J h β κ H T (reducedThreshold d R J h β κ H T) := by
  have ht := zero_lt_one.trans_le hT
  have hp : 0 < reducedThreshold d R J h β κ H T :=
    lt_min zero_lt_one (one_step_threshold_pos d R H _ T hH (dephasingRate_pos d J h β κ hk) ht)
  refine criterion_of_large d R J h β κ hJ hβ hk H hH T ht _ hp ?_
  intro L hl ε he he' A inst P K dec hK hload
  obtain ⟨he1,hε⟩ := le_min_iff.mp he'
  exact mixing_from_Q_half _ (familyGen_gkls J h β κ ε P K _ hk he hK) T ht
    fun O hO => one_step_half_max hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
      H hH.le hload hshort htest hε

theorem finite_size_criterion_nat (n : ℕ) (hn : 1 ≤ n)
    (hr : R = originalSlope d κ H * n)
    (htest : boxVol d R * (uTorus d b (by omega) J h β n + 6 * Real.exp (-(n:ℝ)) +
      2 * Real.exp (-dephasingRate d J h β κ*n)) ≤ 1/4) :
    CriterionConclusion d R J h β κ H n (originalThreshold d R κ H n) :=
  finite_size_criterion hd R hb J h β κ hJ hβ hk n (by exact_mod_cast hn)
    H hH (by exact_mod_cast hr) htest

end
end IsingStability.Stopped
