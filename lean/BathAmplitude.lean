import TorusDavies
import InfluenceScalar

/-! # The sharp signed-rate bound and a maximizing spin configuration -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {d L : ℕ} (J h β : ℝ) (i : TorusSite d L)
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)

def bathSize (d : ℕ) (J h β : ℝ) := Real.tanh (β * (2*(d:ℝ)*J + |h|))

def bathOffset (β w : ℝ) := isingRate β w - isingRate 0 w

def bathAligned (h : ℝ) : Spin (TorusSite d L) := fun _ => decide (0 ≤ h)

theorem bathOffset_loss (m : ℝ) (b : Bool) :
    |bathOffset β (isingLoss b m)| = |Real.tanh (β*m)|/2 := by
  rw [bathOffset, isingRate_loss,isingRate_loss,isingProb_tanh,isingProb_tanh,zero_mul,
    Real.tanh_zero]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [show (1+Real.tanh (β*m))/2 - (1+0)/2 = Real.tanh (β*m)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [↓reduceIte]
  rw [show 1-(1+Real.tanh (β*m))/2-(1-(1+0)/2) = -(Real.tanh (β*m)/2) by ring,
    abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]

include hJ hb in
theorem bathSize_nonneg (d : ℕ) : 0 ≤ bathSize d J h β :=
  influence_tanh_nonneg (by positivity)

include hl hJ hb in
theorem bathOffset_le (x : Spin (TorusSite d L)) :
    |bathOffset β (torusLoss J h i x)| ≤ bathSize d J h β / 2 := by
  rw [torusLoss,bathOffset_loss,bathSize]
  have hx := graphField_abs torusNbr h hJ i x
  rw [torusNbr_card hl,Nat.cast_mul,Nat.cast_ofNat] at hx
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have hu := isingProb_mono hb hi
  have hl' := isingProb_mono hb lo
  rw [isingProb_tanh,isingProb_tanh] at hu
  rw [isingProb_tanh,isingProb_tanh,mul_neg,Real.tanh_neg] at hl'
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by norm_num)

include hl in
theorem bathAligned_field :
    graphField torusNbr J h i (bathAligned h) =
      if 0 ≤ h then 2*(d:ℝ)*J + |h| else -(2*(d:ℝ)*J + |h|) := by
  by_cases hh : 0 ≤ h
  · simp [graphField,bathAligned,hh,spinSign,torusNbr_card hl,abs_of_nonneg hh]
    ring
  simp [graphField,bathAligned,hh,spinSign,torusNbr_card hl,abs_of_neg (not_le.mp hh)]
  ring

include hl hJ hb in
theorem bathOffset_aligned :
    |bathOffset β (torusLoss J h i (bathAligned h))| = bathSize d J h β / 2 := by
  rw [torusLoss,bathOffset_loss,bathAligned_field J h i hl]
  have hn := bathSize_nonneg J h β hJ hb d
  unfold bathSize at *
  split
  · rw [abs_of_nonneg hn]
  rw [mul_neg,Real.tanh_neg,abs_neg,abs_of_nonneg hn]

end
end IsingStability.Stopped
