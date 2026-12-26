import PhaseMO
import ExactChain

/-!
# Proposition 6.3 and the sufficient direction

Only d ≥ 2 needs a real critical inverse temperature. For d = 1
the value of the dummy parameter βc is irrelevant.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def IsingRegion (d : ℕ) (h β βc : ℝ) : Prop := d = 1 ∨ β < βc ∨ h ≠ 0

variable {d : ℕ}

theorem classical_exponential_relaxation (hd : 0 < d) (J h β βc : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β)
    (hcd : CDRInput d) (hm : MOWeakInput d) (hz : MOSubcriticalInput d J βc)
    (hr : IsingRegion d h β βc) : GapRelaxation (uInfinity d J h β) := by
  rcases hβ.eq_or_lt with he|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ.le
  by_cases hh : h = 0
  · subst h
    by_cases h₁ : d = 1
    · subst d
      exact chain_relaxation J β hJ.le hβ
    have hc : β < βc := (hr.resolve_left h₁).resolve_right (not_not.mpr rfl)
    exact subcritical_zero_relaxation (by omega) J β βc hJ hp hc hz
  exact nonzero_field_relaxation hd J h β hJ hh hp hcd hm

theorem stability_of_ising_region (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hcd : CDRInput d) (hm : MOWeakInput d) (hz : MOSubcriticalInput d J βc)
    (hr : IsingRegion d h β βc) : StableForAllBudgets d J h β κ :=
  stability_of_classical_relaxation hd J h β hJ.le hβ κ hk
    (classical_exponential_relaxation hd J h β βc hJ hβ hcd hm hz hr)

end
end IsingStability.Stopped
