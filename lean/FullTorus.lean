import NecessaryRegion
import PhaseProcess

/-!
# Theorem 1.1, parameter identification

The equivalences between dynamical conditions have no Ising citations.
All external hypotheses here are explicit arguments. In one dimension
the first disjunct encodes infinite critical inverse temperature.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def FullTorusCharacterization (d : ℕ) (J h β βc κ : ℝ) (g : ℝ → ℝ) : Prop :=
  (IsingRegion d h β βc ↔ GapRelaxation g) ∧
  (GapRelaxation g ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
  (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ) ∧
  (FixedRangeMixing d J h β κ ↔ StableForAllBudgets d J h β κ)

variable {d : ℕ} (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hs : 2 ≤ d → MSWInput d (βc*J))
include hd hJ hβ hk hs

theorem full_torus_of_sufficiency
    (hp : IsingRegion d h β βc → GapRelaxation (uInfinity d J h β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  let he := finite_volume_equivalences J h β κ hd hJ.le hβ hk
  ⟨⟨hp,relaxation_requires_region hd J h β βc hJ.le hβ hs⟩,he.1,he.2,
    fixed_range_iff_weighted J h β κ hd hJ.le hβ hk⟩

theorem full_torus_characterization
    (hcd : CDRInput d) (hm : MOWeakInput d) (hz : MOSubcriticalInput d J βc) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  full_torus_of_sufficiency hd J h β βc κ hJ hβ hk hs
    (classical_exponential_relaxation hd J h β βc hJ hβ hcd hm hz)

theorem full_torus_of_process (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hc : 0 < β → (h ≠ 0 ∨ 2 ≤ d) → ProcessMarginals J h β M)
    (hcd : CDRInput d)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β →
      MOWeakMixing d J h β → UniformSpinEstimate M)
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β → UniformSpinEstimate M) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  full_torus_of_sufficiency hd J h β βc κ hJ hβ hk hs
    (classical_relaxation_of_process hd J h β βc hJ hβ M hc hcd hm hz)

omit hs in
theorem full_torus_marked (g : ℝ → ℝ) (hg : MarkedClockInput d J h β g)
    (ht : FullTorusCharacterization d J h β βc κ (uInfinity d J h β)) :
    FullTorusCharacterization d J h β βc κ g := by
  have he := (marked_relaxation_iff_stable hd J h β hJ.le hβ g hg κ hk).trans
    (torus_relaxation_iff_stability hd J h β hJ.le hβ κ hk).symm
  exact ⟨ht.1.trans he.symm,he.trans ht.2.1,ht.2.2⟩

theorem sparse_criteria_region
    (hcd : CDRInput d) (hm : MOWeakInput d) (hz : MOSubcriticalInput d J βc) :
    (scaledGapLiminfLE d (uInfinity d J h β) (sparseTimeCutoff d 1) ↔ IsingRegion d h β βc) ∧
    ((∀ B : ℕ, ∃ b : ℕ, B ≤ b ∧ 3 ≤ b ∧
      classicalQuarterTime d J h β b ≤ gapConstant d * b / Real.log b) ↔ IsingRegion d h β βc) := by
  have ht := full_torus_characterization hd J h β βc κ hJ hβ hk hs hcd hm hz
  exact ⟨(sparse_liminf_iff_relaxation hd J h β hJ.le hβ).trans ht.1.symm,
    (one_subsequence_iff hd J h β κ hJ.le hβ hk).trans
      ((torus_relaxation_iff_stability hd J h β hJ.le hβ κ hk).symm.trans ht.1.symm)⟩

end
end IsingStability.Stopped

