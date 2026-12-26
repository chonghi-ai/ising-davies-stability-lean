import CoverScaleCompare

/-! # The exact least admissible time for a local diamond error of one half -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


def coverRoot (m : ℝ) : ℝ :=
  let a := 2*(1-m⁻¹)
  a + Real.sqrt (a^2+2*m⁻¹)

def coverOptTime (d : ℕ) : ℝ := 2 * Real.log (coverRoot (↑(2*(2*d+1)):ℝ))

def coverOptCriterion (d k : ℕ) (J h β ε ν : ℝ) : Prop :=
  4*coverOptTime d*(↑(2*d+1):ℝ)^2*↑(max (2*d+1) k)*coverBudget d J h β ε ν < 1/2

theorem coverRoot_split (m : ℝ) (hm : 0 < m) (y : ℝ) (hy : 0 < y) :
    ∃ b : ℝ, 0 < b ∧ y^2 - 4*(1-m⁻¹)*y - 2*m⁻¹ = b*(y-coverRoot m) := by
  let a := 2*(1-m⁻¹)
  let r := Real.sqrt (a^2 + 2*m⁻¹)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = a^2 + 2*m⁻¹ := Real.sq_sqrt (by positivity)
  have hp : 0 < 2*m⁻¹ := by positivity
  have h : a < r := by nlinarith
  refine ⟨y-a+r,by linarith,?_⟩
  change y^2 - 4*(1-m⁻¹)*y - 2*m⁻¹ = (y-a+r)*(y-(a+r))
  unfold a at hs ⊢
  linarith only [hs]

theorem coverRoot_bounds (m : ℝ) (hm : 2 ≤ m) : coverRoot m ∈ Set.Ioo (2:ℝ) 4 := by
  have hp : 0 < m := by linarith
  obtain ⟨u,hu,he⟩ := coverRoot_split m hp 2 (by norm_num)
  obtain ⟨v,hv,hf⟩ := coverRoot_split m hp 4 (by norm_num)
  have h : m⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num : (0:ℝ) < 2)).mpr hm
  have h' : 0 < m⁻¹ := by positivity
  norm_num at h
  constructor
  · by_contra! hbad
    linarith only [mul_nonneg hu.le (sub_nonneg.mpr hbad),he,h]
  by_contra! hbad
  linarith only [mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr hbad),hf,h']

theorem coverRoot_iff (m : ℝ) (hm : 2 ≤ m) (t : ℝ) :
    2*Real.exp (-t/2) - (2*Real.exp (-t/2)-Real.exp (-t/2)^2)/m ≤ 1/2 ↔
    2*Real.log (coverRoot m) ≤ t := by
  have hp : 0 < m := by linarith
  let y := Real.exp (t/2)
  have hy : 0 < y := Real.exp_pos _
  have hc := (show (0:ℝ) < 2 by norm_num).trans (coverRoot_bounds m hm).1
  obtain ⟨u,hu,he⟩ := coverRoot_split m hp y hy
  rw [neg_div,Real.exp_neg,mul_comm (2:ℝ) (Real.log _),← le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    Real.log_le_iff_le_exp hc]
  change 2*y⁻¹ - (2*y⁻¹-y⁻¹^2)/m ≤ 1/2 ↔ coverRoot m ≤ y
  rw [show coverRoot m ≤ y ↔ 0 ≤ y - coverRoot m from sub_nonneg.symm,← mul_nonneg_iff_of_pos_left hu,← he]
  field_simp
  constructor <;> intro h <;> linarith

theorem coverRoot_dim (d : ℕ) : coverRoot (↑(2*(2*d+1)):ℝ) ∈ Set.Ioo (2:ℝ) 4 :=
  coverRoot_bounds _ (by exact_mod_cast (show (2:ℕ) ≤ 2*(2*d+1) by omega))

theorem coverOptTime_pos (d : ℕ) : 0 < coverOptTime d :=
  mul_pos (by norm_num) (Real.log_pos (lt_trans (by norm_num) (coverRoot_dim d).1))

theorem coverOptTime_lt (d : ℕ) : coverOptTime d < coverFastTime :=
  mul_lt_mul_of_pos_left (Real.log_lt_log (lt_trans (by norm_num) (coverRoot_dim d).1)
    (coverRoot_dim d).2) (by norm_num)

theorem coverOptTime_iff (d : ℕ) (t : ℝ) :
    (let x := Real.exp (-t/2); 2*x-(2*x-x^2)/(↑(2*(2*d+1)):ℝ)) ≤ 1/2 ↔ coverOptTime d ≤ t :=
  coverRoot_iff _ (by exact_mod_cast (show (2:ℕ) ≤ 2*(2*d+1) by omega)) t

end
end IsingStability.Stopped
