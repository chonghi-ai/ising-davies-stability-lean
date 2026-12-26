import Wing30LSI
import Rows29Torus

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section
variable {d L : ℕ} {J h β κ γ t : ℝ}

theorem worst (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hg : 0 < γ) (ls : ∀ I : Finset (TorusSite d L), ∀ τ, FrozenLSI J h β I τ γ)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    frozenWorst J h β A t ≤
      Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
      Real.exp (-(rateFloor d J h β * γ) * t) :=
  frozenWorst_le _ _ _ _ _ _ fun τ x =>
    frozenTV_of_LSI J h β _ τ hl hJ hb γ hg (ls _ τ) x (frozenGibbs_floor J h β _ τ hl hJ hb x) _ ht

theorem regional (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hg : 0 < γ) (ls : ∀ I : Finset (TorusSite d L), ∀ τ, FrozenLSI J h β I τ γ)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (maskCost κ A + 2 * Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2)) *
      Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * γ)*t) := by
  refine (regionD_bounds J h β κ A hl hJ hb hk t ht).2.trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (worst (h := h) hl hJ.le hb hg ls A ht) (by norm_num : (0:ℝ) ≤ 2))).trans
      (decay_combine _ _ _ _ _ (maskCost_bounds κ A).1 (by positivity) ht)

theorem linear (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hg : 0 < γ) (ls : ∀ I : Finset (TorusSite d L), ∀ τ, FrozenLSI J h β I τ γ)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (rowCost κ + 2 * Real.sqrt (Real.log (1 / rateFloor d J h β) / 2)) * A.card *
      Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * γ)*t) := by
  refine (regional hl hJ hb hk hg ls A ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hv : (activeSites A).card ≤ A.card ^ 2 :=
    (Finset.card_filter_le _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hs : Real.sqrt ((activeSites A).card : ℝ) ≤ A.card :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hv⟩
  rw [mul_div_assoc,Real.sqrt_mul (Nat.cast_nonneg _),add_mul,mul_assoc 2,
    mul_comm (Real.sqrt (Real.log (1 / rateFloor d J h β) / 2))]
  exact add_le_add (maskCost_le_rowCost κ A)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by norm_num))

theorem of_LSI (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hg : 0 < γ) (ls : ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L), ∀ τ, FrozenLSI J h β I τ γ) : AllRegionDecay d J h β κ := by
  have hp := rowCost_pos κ
  exact ⟨_,_,add_pos_of_pos_of_nonneg hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _)),
    lt_min (maskRate_pos J h β κ hk d)
      (mul_pos (rateFloor_pos d J h β) hg),
    fun L hl A _ ht => linear hl hJ hb hk hg (ls L hl) A ht⟩


open Susc.Free.SL

theorem corollary82 (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : ENNReal.ofReal β < criticalBeta d J) : AllRegionDecay d J h β κ := by
  obtain ⟨γ,hg,ls⟩ := frozen_LSI hd hJ hb he h
  exact of_LSI hJ hb hk hg ls

theorem subcritical (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : ENNReal.ofReal β < criticalBeta d J) : StableForAllBudgets d J h β κ :=
  (corollary82 hd hJ hb hk he).stability hJ hb hk hd

theorem zero_iff (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ) :
    ENNReal.ofReal β < criticalBeta d J ↔ AllRegionDecay d J 0 β κ :=
  ⟨corollary82 hd hJ hb hk,fun hD =>
    (necessary_stable hd hJ.le hb hk (hD.stability hJ hb hk hd)).resolve_right
      (not_not.mpr rfl)⟩

theorem sub_gap (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) : GapRelaxation (uInfinity d J h β) :=
  (torus_relaxation_iff_stability hd J h β hJ.le hb 0 le_rfl).mpr
    (subcritical hd hJ hb le_rfl he)

end
end IsingStability.Stopped.Wing
