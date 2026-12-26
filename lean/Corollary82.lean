import BDTransfer
import EntropyTV
import BDPoint
import RegionalInfluence

/-! # Corollary 8.2 with three explicit literature inputs -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
    (hJ : 0 < J) (hb : 0 < β) (hk : 0 ≤ κ)
    (C : (Fin d → ℤ) → ℝ) (habf : ABFSummable C) (hlps : LPSInput d J β C) (hbd : BDInput)
include hJ hb habf hlps hbd

theorem subcritical_frozen_TV (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    frozenWorst J h β A t ≤
      Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
      Real.exp (-(rateFloor d J h β * subcriticalGamma d J β C) * t) :=
  frozenWorst_le _ _ _ _ _ _ fun τ x =>
    frozenTV_of_LSI J h β _ τ hl hJ.le hb.le _ (subcriticalGamma_pos d J β C hJ.le hb.le)
      (subcritical_LSI J h β _ τ hl hJ.le hb C habf hlps hbd)
      x (frozenGibbs_floor J h β _ τ hl hJ.le hb.le x) t ht

include hk

theorem subcritical_region_bound (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (maskCost κ A + 2 * Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2)) *
     Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * subcriticalGamma d J β C)*t) := by
  refine (regionD_bounds J h β κ A hl hJ hb.le hk t ht).2.trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (subcritical_frozen_TV J h β A hJ hb C habf hlps hbd hl t ht) (by norm_num : (0:ℝ) ≤ 2))).trans
      (decay_combine _ _ _ _ _ (maskCost_bounds κ A).1 (by positivity) ht)

theorem subcritical_82 : AllRegionDecay d J h β κ := by
  let a := Real.sqrt (Real.log (1 / rateFloor d J h β) / 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  refine ⟨3+2*a,_,by positivity,lt_min (maskRate_pos J h β κ hk d)
    (mul_pos (rateFloor_pos d J h β) (subcriticalGamma_pos d J β C hJ.le hb.le)),fun L hl V t ht => ?_⟩
  refine (subcritical_region_bound J h β κ V hJ hb hk C habf hlps hbd hl t ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hv : (activeSites V).card ≤ V.card ^ 2 :=
    (Finset.card_filter_le _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hs : Real.sqrt ((activeSites V).card : ℝ) ≤ V.card :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hv⟩
  rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg _),add_mul,mul_assoc 2,mul_comm a]
  exact add_le_add (maskCost_bounds κ V).2
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs ha) (by norm_num))

omit hb habf hlps hbd in
theorem corollary_82 (hd : 0 < d) (hβ : 0 ≤ β) (βc : WithTop ℝ) (hsub : (β : WithTop ℝ) < βc)
    (corr : ℝ → (Fin d → ℤ) → ℝ)
    (abf : ∀ b : ℝ, 0 < b → (b : WithTop ℝ) < βc → ABFSummable (corr b))
    (lps : 0 < d → ∀ b : ℝ, 0 < b → (b : WithTop ℝ) < βc → LPSInput d J b (corr b))
    (bd : BDInput) : AllRegionDecay d J h β κ := by
  rcases hβ.eq_or_lt with h0|hp
  · subst β
    exact zero_beta_82 J h κ hJ hk d
  exact subcritical_82 J h β κ hJ hp hk _ (abf β hp hsub) (lps hd β hp hsub) bd

end
end IsingStability.Stopped

