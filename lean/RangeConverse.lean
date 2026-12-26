import Corollary53
import TorusLimit

/-! # The finite-range statement with an arbitrary uniform prefactor. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def FixedRangeMixing (d : ℕ) (J h β κ : ℝ) : Prop :=
  ∀ r ν : ℝ, 0 ≤ r → 0 < ν →
    ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
      (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
      (∀ a, IsGKLS (K a)) → RangeBound P r → StrengthBound P (perturbWeight P K) ν →
        ExponentialMixing (familyGen J h β κ ε P K Finset.univ) (C * ((L^d : ℕ) : ℝ)) c

theorem arbitrary_log_scale (d b : ℕ) (hb : 3 ≤ b) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    max 0 (Real.log (C * ((b^d : ℕ) : ℝ) / (1/2)) / c) ≤
      polyTime d b ((|Real.log (2*C)| + 1)/c) 1 := by
  have hN : (1:ℝ) ≤ ((b^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow d b (by omega)
  have hN' := zero_lt_one.trans_le hN
  refine max_le (polyTime_pos d b _ 1 hb (by positivity)).le ?_
  unfold polyTime
  rw [Real.rpow_one, show C * ((b^d : ℕ) : ℝ) / (1/2) = (2*C) * ((b^d : ℕ) : ℝ) by ring,
    Real.log_mul (by positivity) hN'.ne', Real.log_mul (Real.exp_pos _).ne' hN'.ne',
    Real.log_exp, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  linarith only [mul_nonneg (abs_nonneg (Real.log (2*C))) (Real.log_nonneg hN),
    le_abs_self (Real.log (2*C))]

variable {d : ℕ} (J h β κ : ℝ)

theorem fixed_range_of_weighted (hs : StableForAllBudgets d J h β κ) :
    FixedRangeMixing d J h β κ := by
  intro r ν hr hν
  obtain ⟨ε₀,c,hε,hc,hu⟩ := range_stability_of_budgets J h β κ hs r ν hr hν
  exact ⟨ε₀,8,c,hε,by norm_num,hc,hu⟩

theorem fixed_range_to_log (hk : 0 ≤ κ) (hs : FixedRangeMixing d J h β κ) :
    HasLogTime d (gibbsHalfTime d J h β κ) := by
  obtain ⟨ε₀,C,c,hε,hC,hc,hu⟩ := hs 0 1 le_rfl zero_lt_one
  refine ⟨_, show 0 < (|Real.log (2*C)| + 1)/c by positivity, ?_⟩
  intro L hL
  let P : Empty → TorusSite d L → Prop := fun _ _ => False
  let K : ∀ a, EndBlock (Spin {x // P a x}) := fun a => a.elim
  have hν : StrengthBound P (perturbWeight P K) 1 := by intro x; simp
  have hm : ExponentialMixing (referenceGen d L J h β κ) (C * ((L^d:ℕ):ℝ)) c := by
    simpa only [familyGen, zero_smul, add_zero, referenceGen] using
      hu L hL 0 le_rfl hε.le Empty P K (fun a => a.elim) (fun a => a.elim) hν
  exact (exp_mixing_time_bound _ (zero_gen_gkls J h β κ hk) _ c (by positivity) hc hm
    _ (gibbs_stationary hL J h β κ hk) (1/2) (by norm_num)).trans
    (arbitrary_log_scale d L hL C c hC hc)

theorem fixed_range_iff_weighted (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    FixedRangeMixing d J h β κ ↔ StableForAllBudgets d J h β κ :=
  ⟨fun hs => (log_mixing_iff_stable hd J h β κ hJ hβ hk).mp
    (fixed_range_to_log J h β κ hk hs),fixed_range_of_weighted J h β κ⟩

theorem finite_volume_equivalences (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    (GapRelaxation (uInfinity d J h β) ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
    (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ) :=
  let hq := polylog_mixing_iff_stable hd J h β κ hJ hβ hk
  ⟨(torus_relaxation_iff_stability hd J h β hJ hβ κ hk).trans hq.symm,
    hq.trans (fixed_range_iff_weighted J h β κ hd hJ hβ hk).symm⟩

end
end IsingStability.Stopped

