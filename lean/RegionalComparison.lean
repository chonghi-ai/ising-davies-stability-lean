import RegionalTimes

/-! # Two simultaneous clocks for the half and quarter thresholds -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

def logDelay (B c : ℝ) := Real.log (max 1 (4*B)) / c

theorem logDelay_nonneg (B c : ℝ) (hc : 0 < c) : 0 ≤ logDelay B c :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) hc.le

theorem logDelay_quarter (B c t : ℝ) (hc : 0 < c) (ht : logDelay B c ≤ t) :
    B * Real.exp (-c*t) ≤ 1/4 := by
  have he : 4*B ≤ Real.exp (c*t) := by
    apply (le_max_right 1 (4*B)).trans
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [mul_comm c t]
    exact (div_le_iff₀ hc).mp ht
  rw [neg_mul, Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

include hl hJ hb hk

theorem regionD_half_of_quarter (s t : ℝ) (hs : 0 ≤ s) (hq : frozenWorst J h β A s ≤ 1/4)
    (ht : max (2*s) (logDelay (maskCost κ A) (maskRate d J h β κ)) ≤ t) :
    regionD J h β κ A t ≤ 1/2 := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp ht
  have hd := frozenWorst_double J h β A hl s t hs hq h1
  have he := logDelay_quarter _ _ _ (maskRate_pos J h β κ hk d) h2
  exact (regionD_bounds J h β κ A hl hJ hb hk t (by linarith)).2.trans (by linarith)

theorem regional_time_comparison :
    frozenQuarter J h β A ≤ regionHalf J h β κ A ∧
    regionHalf J h β κ A ≤ max (2*frozenQuarter J h β A)
      (logDelay (maskCost κ A) (maskRate d J h β κ)) := by
  constructor
  · obtain ⟨ht,hu⟩ := (regionHalf_le J h β κ A hl hJ hb hk _).mp le_rfl
    exact (frozenQuarter_le J h β A hl _).mpr
      ⟨ht,by linarith only [hu,(regionD_bounds J h β κ A hl hJ hb hk _ ht).1]⟩
  · obtain ⟨hs,hq⟩ := (frozenQuarter_le J h β A hl _).mp le_rfl
    exact (regionHalf_le J h β κ A hl hJ hb hk _).mpr
      ⟨le_max_of_le_left (by positivity),regionD_half_of_quarter J h β κ A hl hJ hb hk _ _
        hs hq le_rfl⟩

theorem strict_region_sandwich :
    regionHalf J h β κ A ≤ strictHalfTime (regionD J h β κ A) ∧
    strictHalfTime (regionD J h β κ A) ≤ 2 * regionHalf J h β κ A := by
  refine ⟨closed_time_le_strict _ _ (by norm_num)
    (regionD_limit J h β κ A hl hJ hb hk),?_⟩
  let T := regionHalf J h β κ A
  have hT : 0 ≤ T ∧ regionD J h β κ A T ≤ 1/2 :=
    (regionHalf_le J h β κ A hl hJ hb hk T).mp le_rfl
  have hm := mixing_at_successive_times _ _ (gkls_semigroup _
    (regionSubsystem_gkls J h β κ A hk)) (restriction_projection J h β κ A hl hJ hb hk)
  have he : regionD J h β κ A (2*T) ≤ 1/4 := by
    rw [two_mul]
    refine (hm.2 T T hT.1 hT.1).trans ?_
    have hn : 0 ≤ regionD J h β κ A T :=
      (mul_nonneg (by norm_num) (frozenWorst_nonneg J h β A T)).trans
        (regionD_bounds J h β κ A hl hJ hb hk T hT.1).1
    change regionD J h β κ A T * regionD J h β κ A T ≤ 1/4
    nlinarith [hT.2]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hz : 0 ≤ 2*T := by linarith [hT.1]
  have hu := (regionD_mono J h β κ A hl hJ hb hk
    (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr (add_nonneg hz hε.le)) (le_add_of_nonneg_right hε.le)).trans he
  exact csInf_le ⟨0,fun _ hu' => hu'.1.le⟩ ⟨add_pos_of_nonneg_of_pos hz hε,
      hu.trans_lt (by norm_num)⟩

end
end IsingStability.Stopped

