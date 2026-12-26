import Lemma44
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Energy-loss convention for the Ising heat bath

A true bit represents spin +1. A positive frequency is the energy of the
initial state minus that of the final state. The probability of writing a
positive spin is distinct from the probability of flipping the current bit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def spinSign (b : Bool) : ℝ := if b then 1 else -1

def isingRate (β ω : ℝ) : ℝ := (1 + Real.exp (-β * ω))⁻¹

def isingProb (β m : ℝ) : ℝ := isingRate β (2 * m)

def isingLoss (b : Bool) (m : ℝ) : ℝ := if b then -(2 * m) else 2 * m

theorem isingRate_pos (β ω : ℝ) : 0 < isingRate β ω := by
  unfold isingRate
  positivity

theorem isingRate_neg (β ω : ℝ) : isingRate β (-ω) = 1 - isingRate β ω := by
  unfold isingRate
  rw [mul_neg, Real.exp_neg]
  have h := Real.exp_pos (-β * ω)
  field_simp
  ring

theorem isingProb_mem (β m : ℝ) : isingProb β m ∈ Set.Icc 0 1 := by
  have h := isingRate_pos β (-(2 * m))
  rw [isingRate_neg] at h
  exact ⟨(isingRate_pos _ _).le, (sub_pos.mp h).le⟩

theorem isingRate_loss (β m : ℝ) (b : Bool) :
    isingRate β (isingLoss b m) = if b then 1 - isingProb β m else isingProb β m := by
  cases b
  · rfl
  · exact isingRate_neg β (2 * m)

theorem isingProb_tanh (β m : ℝ) : isingProb β m = (1 + Real.tanh (β * m)) / 2 := by
  unfold isingProb isingRate
  rw [show -β * (2 * m) = -(β * m + β * m) by ring,
    Real.tanh_eq, Real.exp_neg, Real.exp_add, Real.exp_neg]
  have h := Real.exp_pos (β * m)
  field_simp
  ring

/-- The reverse frequency satisfies the KMS ratio for this bath. -/
theorem isingRate_reverse (β ω : ℝ) :
    isingRate β (-ω) = Real.exp (-β * ω) * isingRate β ω := by
  rw [isingRate_neg]
  unfold isingRate
  have h := Real.exp_pos (-β * ω)
  field_simp
  ring

theorem isingRate_balance (β E F : ℝ) :
    Real.exp (-β * E) * isingRate β (E-F) = Real.exp (-β * F) * isingRate β (F-E) := by
  rw [show F-E = -(E-F) by ring, isingRate_reverse, ← mul_assoc, ← Real.exp_add]
  rw [show -β * F + -β * (E-F) = -β * E by ring]

theorem isingRate_mono {β : ℝ} (hb : 0 ≤ β) : Monotone (isingRate β) := by
  intro x y h
  unfold isingRate
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply add_le_add_right
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb))

theorem isingProb_mono {β : ℝ} (hb : 0 ≤ β) : Monotone (isingProb β) := by
  intro x y h
  exact isingRate_mono hb (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))

theorem spinSign_mono : Monotone spinSign := by
  intro a b hab
  cases a <;> cases b <;> simp_all [spinSign, Bool.le_iff_imp]

end
end IsingStability.Stopped
