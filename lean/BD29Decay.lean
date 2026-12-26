import BD29Pin
import RegionalInfluence

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} {J h β κ X t : ℝ}

theorem row_worst (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    frozenWorst J h β A t ≤
      Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
      Real.exp (-(rateFloor d J h β * rowGamma d J β X) * t) :=
  frozenWorst_le _ _ _ _ _ _ fun τ x => row_TV hl hJ hb hu bd _ τ x ht

theorem row_region (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 < β) (hk : 0 ≤ κ)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (maskCost κ A + 2 * Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2)) *
      Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * rowGamma d J β X)*t) := by
  refine (regionD_bounds J h β κ A hl hJ hb.le hk t ht).2.trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (row_worst (h := h) hl hJ.le hb hu bd A ht) (by norm_num : (0:ℝ) ≤ 2))).trans
      (decay_combine _ _ _ _ _ (maskCost_bounds κ A).1 (by positivity) ht)

/-- The dephasing branch can use coefficient 1 instead of 3. -/
def rowCost (κ : ℝ) : ℝ := if κ = 0 then 3 else 1

theorem rowCost_pos (κ : ℝ) : 0 < rowCost κ := by
  unfold rowCost
  split <;> norm_num

theorem maskCost_le_rowCost (κ : ℝ) (A : Finset (TorusSite d L)) :
    maskCost κ A ≤ rowCost κ * A.card := by
  by_cases hk : κ = 0
  · simpa only [rowCost,hk,ite_true] using (maskCost_bounds κ A).2
  simp [rowCost,maskCost,hk]

theorem row_region_linear (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 < β) (hk : 0 ≤ κ)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (rowCost κ + 2 * Real.sqrt (Real.log (1 / rateFloor d J h β) / 2)) * A.card *
      Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * rowGamma d J β X)*t) := by
  refine (row_region hl hJ hb hk hu bd A ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hv : (activeSites A).card ≤ A.card ^ 2 :=
    (Finset.card_filter_le _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hs : Real.sqrt ((activeSites A).card : ℝ) ≤ A.card :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hv⟩
  rw [mul_div_assoc,Real.sqrt_mul (Nat.cast_nonneg _),add_mul,mul_assoc 2,
    mul_comm (Real.sqrt (Real.log (1 / rateFloor d J h β) / 2))]
  exact add_le_add (maskCost_le_rowCost κ A)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by norm_num))

theorem rows_decay_pos (hJ : 0 < J) (hb : 0 < β) (hk : 0 ≤ κ)
    (hrow : ∀ L : ℕ, 3 ≤ L → ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X)
    (bd : BDInput) : AllRegionDecay d J h β κ := by
  have hp := rowCost_pos κ
  exact ⟨_,_,add_pos_of_pos_of_nonneg hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _)),
    lt_min (maskRate_pos J h β κ hk d)
      (mul_pos (rateFloor_pos d J h β) (rowGamma_pos d hJ.le hb.le X)),
    fun L hl A _ ht => row_region_linear hl hJ hb hk (hrow L hl) bd A ht⟩

theorem rows_decay (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hrow : ∀ L : ℕ, 3 ≤ L → ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X)
    (bd : BDInput) : AllRegionDecay d J h β κ := by
  rcases hb.eq_or_lt with he|hp
  · subst β
    exact zero_beta_82 J h κ hJ hk d
  exact rows_decay_pos hJ hp hk hrow bd

theorem rows_decay_or_zero (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : 0 < β → BDInput ∧ ∃ Y : ℝ,
      ∀ L : ℕ, 3 ≤ L → ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ Y) :
    AllRegionDecay d J h β κ := by
  rcases hb.eq_or_lt with he|hb'
  · subst β
    exact zero_beta_82 J h κ hJ hk d
  obtain ⟨bd,_,hr⟩ := hp hb'
  exact rows_decay_pos hJ hb' hk hr bd

end
end IsingStability.Stopped
