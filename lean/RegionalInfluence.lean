import Corollary73
import Lemma81

/-! # Direct influence estimates for every region -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

def AllRegionDecay (d : ℕ) (J h β κ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ A : Finset (TorusSite d L),
    ∀ t : ℝ, 0 ≤ t → regionD J h β κ A t ≤ C * A.card * Real.exp (-c*t)

theorem decay_combine (B b c r t : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    B * Real.exp (-c*t) + 2*(b * Real.exp (-r*t)) ≤
    (B+2*b) * Real.exp (-min c r*t) := by
  rw [add_mul,← mul_assoc 2]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c r)) ht)) hB)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c r)) ht)) (by positivity))

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

include hJ hb hk

theorem regional_influence_bound (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
      (maskCost κ A + 2*(activeSites A).card) *
      Real.exp (-min (maskRate d J h β κ) (influenceRate d J h β)*t) := by
  refine (regionD_bounds J h β κ A hl hJ hb hk t ht).2.trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (region_influence_decay J h β hJ.le hb hl A t ht) (by norm_num : (0:ℝ) ≤ 2))).trans
      (decay_combine _ _ _ _ _ (maskCost_bounds κ A).1 (by positivity) ht)

omit hk in
theorem regional_influence_zero_bath (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    regionD J h β 0 A t ≤ 5 * (activeSites A).card *
      Real.exp (-min (rateFloor d J h β) (influenceRate d J h β)*t) := by
  have ht' := regional_influence_bound J h β 0 A hJ hb le_rfl hl t ht
  simpa only [maskCost,maskRate,ite_true,
    show ∀ n : ℝ, 3*n + 2*n = 5*n from fun n => by ring] using ht'

theorem direct_82 (d : ℕ) (hr : 0 < influenceRate d J h β) : AllRegionDecay d J h β κ := by
  refine ⟨5,_,by norm_num,lt_min (maskRate_pos J h β κ hk d) hr,fun L hL U t ht => ?_⟩
  refine (regional_influence_bound J h β κ U hJ hb hk hL t ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have he : ((activeSites U).card : ℝ) ≤ U.card :=
    by exact_mod_cast (show (activeSites U).card ≤ U.card from Finset.card_filter_le _ _)
  linarith [(maskCost_bounds κ U).2]

omit hb in
theorem zero_beta_82 (d : ℕ) : AllRegionDecay d J h 0 κ := by
  apply direct_82 J h 0 κ hJ le_rfl hk d
  have hmax := influenceMax_le d J h 0 hJ.le le_rfl
  simp only [zero_mul,Real.tanh_zero] at hmax
  unfold influenceRate
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hmax).trans_lt zero_lt_one)

end
end IsingStability.Stopped

