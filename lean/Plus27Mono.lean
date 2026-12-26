import Plus27Energy
import Plus27Compare

/-! # Plus magnetisation is nonnegative and increases with inverse temperature -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d n : ℕ} {J β β' : ℝ}

theorem sitePlus_nonneg (hJ : 0 ≤ J) (hb : 0 ≤ β) (v : slabBox d n) :
    0 ≤ sitePlus J β v := by
  rw [sitePlus_mean]
  exact exponent_pos _ stubObs_sign stubWeight_nonneg (mul_nonneg hb hJ) (sign_at v)

theorem sitePlus_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : β ≤ β') (v : slabBox d n) :
    sitePlus J β v ≤ sitePlus J β' v := by
  rw [sitePlus_mean,sitePlus_mean]
  exact exponent_mono _ stubObs_sign stubWeight_nonneg (mul_nonneg hb hJ)
    (mul_le_mul_of_nonneg_right ht hJ) (sign_at v)

theorem boxPlus_nonneg (hJ : 0 ≤ J) (hb : 0 ≤ β) (d n : ℕ) :
    0 ≤ boxPlus d J β n := by
  rw [← sitePlus_centre]
  exact sitePlus_nonneg hJ hb _

theorem boxPlus_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : β ≤ β') (d n : ℕ) :
    boxPlus d J β n ≤ boxPlus d J β' n := by
  rw [← sitePlus_centre,← sitePlus_centre]
  exact sitePlus_mono hJ hb ht _

theorem slabMStar_nonneg (hJ : 0 ≤ J) (hb : 0 ≤ β) (d : ℕ) :
    0 ≤ slabMStar d J β :=
  le_ciInf (boxPlus_nonneg hJ hb d)

theorem slabMStar_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : β ≤ β') (d : ℕ) :
    slabMStar d J β ≤ slabMStar d J β' :=
  le_ciInf fun k => (slabMStar_le d J β k).trans (boxPlus_mono hJ hb ht d k)

end Susc.Free.SL
end
end IsingStability.Stopped
