import Plus27Region

/-! # Theorem 1.1 with the extended critical inverse temperature -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

def ExtendedTorus (d : ℕ) (J h β κ : ℝ) : Prop :=
  ((ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0) ↔ GapRelaxation (uInfinity d J h β)) ∧
  (GapRelaxation (uInfinity d J h β) ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
  (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ) ∧
  (FixedRangeMixing d J h β κ ↔ StableForAllBudgets d J h β κ)

variable {d : ℕ} {J h β κ : ℝ}

theorem cut_extended (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → ENNReal.ofReal β < criticalBeta d J →
      MOResetConditions d J 0 β → MeanRelaxation (phaseMean d J 0 β)) :
    ExtendedTorus d J h β κ := by
  have he := finite_volume_equivalences J h β κ hd hJ.le hb hk
  refine ⟨⟨?_, fun hq => cut_region hd hJ.le hb hk hf (he.1.mp hq)⟩, he.1, he.2,
    fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩
  intro hr
  rcases hb.eq_or_lt with heq|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ.le
  by_cases hh : h = 0
  · subst h
    by_cases h₁ : d = 1
    · subst d
      exact chain_relaxation J β hJ.le hb
    exact phase_mean_relaxation hd J 0 β hJ.le hb
      (hz (by omega) rfl hp (hr.resolve_right (not_not.mpr rfl))
        (phase_reset_conditions J 0 β d hJ.le hb))
  exact phase_mean_relaxation hd J h β hJ.le hb
    (hm hp hh (phase_reset_conditions J h β d hJ.le hb) (point_weak_mixing J h β (hc hp hh)))

end Susc.Free.SL
end
end IsingStability.Stopped
