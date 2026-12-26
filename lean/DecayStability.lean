import RegionalBridge
import RegionalInfluence

/-! # Logarithmic mixing and weighted stability from a uniform exponential estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

theorem logDelay_linear (B c : ℝ) (n : ℕ) (hc : 0 < c) :
    logDelay (B*n) c ≤ ((Real.log (max 1 (4*B)) + 1) / c) * regionLog n := by
  let b := max 1 (4*B)
  have h1 : 1 ≤ b := le_max_left _ _
  have h2 := regionLog_ge_one n
  have h3 : 1 ≤ max 1 (n:ℝ) := le_max_left _ _
  have hu : max 1 (4*(B*n)) ≤ b * max 1 (n:ℝ) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le h1 h3
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)
  have he := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity)] at he
  have hm : Real.log (max 1 (n:ℝ)) ≤ regionLog n := by
    unfold regionLog
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    linarith
  rw [logDelay,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  change _ ≤ (Real.log b + 1) * regionLog n
  nlinarith [Real.log_nonneg h1]

variable {d : ℕ} {J h β κ : ℝ}
    (hD : AllRegionDecay d J h β κ) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
include hD hJ hb hk

theorem AllRegionDecay.logarithmic :
    ∃ K : ℝ, 0 < K ∧ ∀ L, 3 ≤ L → ∀ A : Finset (TorusSite d L),
       regionHalf J h β κ A ≤ K * regionLog A.card := by
  obtain ⟨B,c,_,hc,hbound⟩ := hD
  refine ⟨(Real.log (max 1 (4*B)) + 1) / c,
    div_pos (add_pos_of_nonneg_of_pos (Real.log_nonneg (le_max_left _ _)) zero_lt_one) hc,
    fun L hl A => ?_⟩
  refine le_trans ?_ (logDelay_linear B c A.card hc)
  have hn := logDelay_nonneg (B*A.card) c hc
  exact (regionHalf_le J h β κ A hl hJ hb hk _).mpr
    ⟨hn,(hbound L hl A _ hn).trans ((logDelay_quarter _ _ _ hc le_rfl).trans (by norm_num))⟩

theorem AllRegionDecay.frozen (F : RegionClass d) : FrozenPoly F J h β := by
  obtain ⟨K,hK,hq⟩ := hD.logarithmic hJ hb hk
  refine (corollary_73 F J h β κ hJ hb hk).mp ⟨K,1,hK,zero_lt_one,fun L hl A _ => ?_⟩
  rw [Real.rpow_one]
  exact hq L hl A

theorem AllRegionDecay.stability (hd : 0 < d) : StableForAllBudgets d J h β κ :=
  weighted_stability_of_frozen_balls J h β κ hJ hb hk hd zero_lt_one
    (hD.frozen hJ hb hk (ballClass d 1))

end
end IsingStability.Stopped

