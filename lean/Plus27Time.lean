import Plus27Periodic

/-! # Explicit all-size spectral and mixing bounds from the shell test -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d L : ℕ} {J β κ K W : ℝ}

/-- The endpoint width is L for odd L and L-1 for even L. -/
def timeFactor (L : ℕ) (W : ℝ) : ℝ := 1 + (((L-1)/2 : ℕ) : ℝ)/W

theorem timeFactor_pos (L : ℕ) (hp : 0 < W) : 0 < timeFactor L W := by
  unfold timeFactor
  positivity

theorem charged_gap (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W)
    (hl : 3 ≤ L) : mswSpectralGap d L (β*J) ≤ (timeFactor L W)⁻¹ := by
  have hc : timeFactor L W ≤ chi d L J β :=
    charged_chi hK hk h hl (R := (L-1)/2) (by omega)
  apply (gap_bound hl J β d).trans
  simpa only [one_div] using one_div_le_one_div_of_le (timeFactor_pos L (charged_pos hK h)) hc

theorem charged_distance (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W)
    (hl : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / timeFactor L W) ≤ gibbsDistance d L J 0 β κ t := by
  apply le_trans _ (msw_distance d hl J β κ t hκ ht)
  rw [Real.exp_le_exp,div_eq_mul_inv,mul_comm,← neg_mul_eq_mul_neg,← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (charged_gap hK hk h hl)) ht

theorem charged_mixing (hJ : 0 ≤ J) (hb : 0 ≤ β) (hκ : 0 ≤ κ)
    (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W) (hl : 3 ≤ L)
    {δ : ℝ} (hδ : 0 < δ) :
    Real.log (1/δ) * timeFactor L W ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ := by
  have ht := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J 0 β κ hκ) _
    (gibbs_stationary hl J 0 β κ hκ) δ (gibbs_time_exists (d:=d) hl J 0 β κ hJ hb hκ δ hδ)
    _ le_rfl
  have he := (charged_distance hκ hK hk h hl ht.1).trans ht.2
  rw [div_eq_mul_inv,mul_comm,← neg_mul_eq_mul_neg,← neg_mul] at he
  simpa only [div_inv_eq_mul] using
    eigen_time_scalar (inv_pos.mpr (timeFactor_pos L (charged_pos hK h))) hδ he

theorem charged_time (hJ : 0 ≤ J) (hb : 0 ≤ β) (hκ : 0 ≤ κ)
    (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W) (hl : 3 ≤ L) :
    Real.log 2 * timeFactor L W ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L := by
  obtain ⟨ha,hb'⟩ := msw_time d hl J β κ hJ hb hκ
  have he := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (msw_gap_eigen d hl J β).1 (charged_gap hK hk h hl)
  rw [div_inv_eq_mul] at he
  exact ⟨he.trans ha,hb'⟩

end Susc.Free.SL
end
end IsingStability.Stopped
