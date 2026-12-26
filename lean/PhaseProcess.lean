import PhaseWindow
import PhaseRelaxation

/-!
# Proposition 6.3 with an independent process observable

M is an origin spin mean indexed by the initial configuration. The
external MO estimates concern M, never the torus limit. The link to
the specified dynamics is a separate, local clock-law hypothesis.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d : ℕ}

def UniformSpinEstimate (M : Spin (PhaseSite d) → ℝ → ℝ) : Prop :=
  ∃ z C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ σ t, 0 ≤ t → |M σ t - z| ≤ C * Real.exp (-c*t)

/-- The process need only supply the marginals for the two constant initial conditions. -/
def ProcessMarginals (J h β : ℝ) (M : Spin (PhaseSite d) → ℝ → ℝ) : Prop :=
  SignedClockInput d J h β (fun a => M (fun _ => a))

theorem process_relaxation (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hc : ProcessMarginals J h β M) (hr : UniformSpinEstimate M) :
    GapRelaxation (uInfinity d J h β) :=
  phase_mean_relaxation hd J h β hJ hβ
    (mean_relaxation_of_bridge hd J h β _ (mean_bridge_of_signed_clock hd J h β _ hc)
      (restrict_origin_estimate M hr))

theorem nonzero_field_of_process (hd : 0 < d) (J h β : ℝ)
    (hJ : 0 < J) (hh : h ≠ 0) (hβ : 0 < β) (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hc : ProcessMarginals J h β M)
    (hcd : CDRInput d)
    (hm : MOResetConditions d J h β → MOWeakMixing d J h β → UniformSpinEstimate M) :
    GapRelaxation (uInfinity d J h β) :=
  process_relaxation hd J h β hJ.le hβ.le M hc
    (hm (phase_reset_conditions J h β d hJ.le hβ.le)
      ((mo_weak_iff_gibbs d J h β).mpr (cdr_weak_mixing J h β hJ hh hβ hcd)))

theorem subcritical_zero_of_process (hd : 2 ≤ d) (J β βc : ℝ)
    (hJ : 0 < J) (hβ : 0 < β) (hb : β < βc) (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hc : ProcessMarginals J 0 β M)
    (hz : β < βc → MOResetConditions d J 0 β → UniformSpinEstimate M) :
    GapRelaxation (uInfinity d J 0 β) :=
  process_relaxation (by omega) J 0 β hJ.le hβ.le M hc
    (hz hb (phase_reset_conditions J 0 β d hJ.le hβ.le))

/-- The four-case result also admits data only at the given parameters. -/
theorem classical_relaxation_of_process (hd : 0 < d) (J h β βc : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hc : 0 < β → (h ≠ 0 ∨ 2 ≤ d) → ProcessMarginals J h β M)
    (hcd : CDRInput d)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β →
      MOWeakMixing d J h β → UniformSpinEstimate M)
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β → UniformSpinEstimate M)
    (hr : IsingRegion d h β βc) : GapRelaxation (uInfinity d J h β) := by
  rcases hβ.eq_or_lt with he|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ.le
  by_cases hh : h = 0
  · subst h
    by_cases h₁ : d = 1
    · subst d
      exact chain_relaxation J β hJ.le hβ
    have hb : β < βc := (hr.resolve_left h₁).resolve_right (not_not.mpr rfl)
    have hd₂ : 2 ≤ d := by omega
    exact subcritical_zero_of_process hd₂ J β βc hJ hp hb M
      (hc hp (.inr hd₂)) (hz hd₂ rfl hp)
  exact nonzero_field_of_process hd J h β hJ hh hp M (hc hp (.inl hh)) hcd (hm hp hh)

end
end IsingStability.Stopped
