import InfluenceScalar
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! # Numerical test for the single-site commuting cover at inverse temperature zero -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


def coverTime : ℝ := 2 * Real.log 5

def coverFactor (d k : ℕ) : ℝ :=
  8 * Real.log 5 * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k)

def coverBudget (d : ℕ) (J h β ε ν : ℝ) : ℝ :=
  (↑(2*d+1) : ℝ) * Real.tanh (β * (2*(d:ℝ)*J + |h|)) + ε*ν

def coverCriterion (d k : ℕ) (J h β ε ν : ℝ) : Prop :=
  coverFactor d k * coverBudget d J h β ε ν < 1/2

theorem coverTime_pos : 0 < coverTime :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem coverTime_decay : Real.exp (-coverTime) + 2*Real.exp (-coverTime/2) = 11/25 := by
  rw [coverTime, show -(2 * Real.log 5)/2 = -Real.log 5 by ring,
    Real.exp_neg, two_mul,Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem coverTime_decay_lt (t : ℝ) (ht : coverTime ≤ t) :
    Real.exp (-t) + 2*Real.exp (-t/2) < 1/2 := by
  have h : Real.exp (-coverTime) + 2*Real.exp (-coverTime/2) < 1/2 := by
    rw [coverTime_decay]
    norm_num
  exact lt_of_le_of_lt (add_le_add (Real.exp_le_exp.mpr (neg_le_neg ht))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))) h

theorem coverFactor_pos (d k : ℕ) : 0 < coverFactor d k := by
  have h : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hm : 0 < max (2*d+1) k := lt_max_of_lt_left (by omega)
  unfold coverFactor
  positivity

theorem coverFactor_eq (d k : ℕ) :
    coverFactor d k = 4*coverTime*(↑(2*d+1) : ℝ)^2*↑(max (2*d+1) k) := by
  unfold coverFactor coverTime
  ring

theorem coverBudget_nonneg (d : ℕ) (J h β ε ν : ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν) :
    0 ≤ coverBudget d J h β ε ν :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (influence_tanh_nonneg (by positivity)))
    (mul_nonneg he hn)

theorem coverCriterion_apply (d k : ℕ) (J h β ε ν s : ℝ)
    (hs : s ≤ coverBudget d J h β ε ν) (hc : coverCriterion d k J h β ε ν) :
    4*coverTime * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) * s < 1/2 := by
  rw [← coverFactor_eq]
  exact (mul_le_mul_of_nonneg_left hs (coverFactor_pos d k).le).trans_lt hc

theorem coverCriterion_expand (d k : ℕ) (J h β ε ν : ℝ) :
    coverCriterion d k J h β ε ν ↔
    8*Real.log 5 * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) *
      ((↑(2*d+1) : ℝ) * Real.tanh (β * (2*(d:ℝ)*J + |h|)) + ε*ν) < 1/2 :=
  Iff.rfl

end
end IsingStability.Stopped
