import RegionalPoly

/-! # Corollary 7.3 with arbitrary region classes and uniform boundary quantifiers -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

variable {d : ℕ} (F : RegionClass d) (J h β κ : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
include hJ hb hk

theorem corollary_73 : QuantumPoly F J h β κ ↔ FrozenPoly F J h β := by
  constructor
  · rintro ⟨a,q,ha,hq,hu⟩
    exact ⟨a,q,ha,hq,fun L hl A hA =>
      (regional_time_comparison J h β κ A hl hJ hb hk).1.trans (hu L hl A hA)⟩
  rintro ⟨a,q,ha,hq,hu⟩
  let c := maskRate d J h β κ
  let b := (Real.log 12 + 1) / c
  have hc : 0 < c := maskRate_pos J h β κ hk d
  have hb' : 0 < b := div_pos (add_pos (Real.log_pos (by norm_num)) zero_lt_one) hc
  refine ⟨max (2*a) b, max q 1, lt_max_of_lt_left (by positivity),
    lt_max_of_lt_right zero_lt_one,fun L hl A hA => ?_⟩
  have hx := regionLog_ge_one A.card
  have hr : 0 ≤ regionLog A.card ^ (max q 1) :=
    Real.rpow_nonneg (zero_le_one.trans hx) _
  refine (regional_time_comparison J h β κ A hl hJ hb hk).2.trans (max_le ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left (hu L hl A hA) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_left q 1))
      (by positivity : 0 ≤ 2*a)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  · refine (logDelay_uniform _ c _ hc (maskCost_bounds κ A).2).trans ?_
    have hlin : regionLog A.card ≤ regionLog A.card ^ (max q 1) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (le_max_right q 1)
    exact (mul_le_mul_of_nonneg_left hlin hb'.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)

theorem corollary_73_strict : StrictQuantumPoly F J h β κ ↔ FrozenPoly F J h β :=
  (regional_strict_iff F J h β κ hJ hb hk).trans (corollary_73 F J h β κ hJ hb hk)

end
end IsingStability.Stopped

