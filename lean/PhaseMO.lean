import PhaseInvariant
import PhaseTransfer

/-!
# Two independent Martinelli–Olivieri inputs

The dynamical theorems are exposed as propositions. Their common
observable is the single spin at the origin, tested at the two constant
initial configurations. The direct subcritical input uses the given
critical value for coupling J. It has no dependence on CDR.

The aliases used in the final statements specialize directly to the
torus-limit means. The adapters below can instead take external process
means, with their identification specified as a separate hypothesis.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev OriginMeans := ℝ → ℝ → ℝ → Bool → ℝ → ℝ

/-- MO Theorem 3.1, restricted to the nonzero-field branch. -/
def MOWeakFor (d : ℕ) (M : OriginMeans) : Prop :=
  ∀ J h β : ℝ, 0 < J → h ≠ 0 → 0 < β → MOResetConditions d J h β →
    MOWeakMixing d J h β → MeanRelaxation (M J h β)

/-- MO Theorem 5.1(a), restricted to zero field and positive inverse temperature. -/
def MOSubcriticalFor (d : ℕ) (J βc : ℝ) (M : OriginMeans) : Prop :=
  2 ≤ d → 0 < J → ∀ β : ℝ, 0 < β → β < βc → MOResetConditions d J 0 β →
    MeanRelaxation (M J 0 β)

def MOWeakInput (d : ℕ) : Prop := MOWeakFor d (phaseMean d)

def MOSubcriticalInput (d : ℕ) (J βc : ℝ) : Prop := MOSubcriticalFor d J βc (phaseMean d)

variable {d : ℕ}

/-- Restrict a uniform estimate over all initial states without changing its constants. -/
theorem restrict_origin_estimate (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hu : ∃ z C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ σ t, 0 ≤ t → |M σ t - z| ≤ C * Real.exp (-c*t)) :
    MeanRelaxation (fun a => M (fun _ => a)) := by
  obtain ⟨z,C,c,hC,hc,hb⟩ := hu
  exact ⟨z,C,c,hC,hc,fun a => hb (fun _ => a)⟩

theorem mo_weak_of_bridge (hd : 0 < d) (M : OriginMeans) (hm : MOWeakFor d M)
    (he : ∀ J h β, 0 < J → h ≠ 0 → 0 < β → MeanBridge d J h β (M J h β)) :
    MOWeakInput d := by
  intro J h β hJ hh hβ hq hw
  exact mean_relaxation_of_bridge hd J h β _ (he J h β hJ hh hβ) (hm J h β hJ hh hβ hq hw)

theorem mo_subcritical_of_bridge (J βc : ℝ) (M : OriginMeans)
    (hz : MOSubcriticalFor d J βc M)
    (he : 2 ≤ d → 0 < J → ∀ β, 0 < β → β < βc → MeanBridge d J 0 β (M J 0 β)) :
    MOSubcriticalInput d J βc := by
  intro hd hJ β hβ hc hq
  exact mean_relaxation_of_bridge (by omega) J 0 β _ (he hd hJ β hβ hc) (hz hd hJ β hβ hc hq)

theorem nonzero_field_relaxation (hd : 0 < d) (J h β : ℝ)
    (hJ : 0 < J) (hh : h ≠ 0) (hβ : 0 < β)
    (hcd : CDRInput d) (hm : MOWeakInput d) : GapRelaxation (uInfinity d J h β) := by
  have hw := (mo_weak_iff_gibbs d J h β).mpr (cdr_weak_mixing J h β hJ hh hβ hcd)
  have hq := phase_reset_conditions J h β d hJ.le hβ.le
  exact phase_mean_relaxation hd J h β hJ.le hβ.le (hm J h β hJ hh hβ hq hw)

theorem subcritical_zero_relaxation (hd : 2 ≤ d) (J β βc : ℝ)
    (hJ : 0 < J) (hβ : 0 < β) (hc : β < βc)
    (hz : MOSubcriticalInput d J βc) : GapRelaxation (uInfinity d J 0 β) :=
  phase_mean_relaxation (by omega) J 0 β hJ.le hβ.le
    (hz hd hJ β hβ hc (phase_reset_conditions J 0 β d hJ.le hβ.le))

end
end IsingStability.Stopped
