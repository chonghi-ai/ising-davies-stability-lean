import Cut27Necessity
import Plus27Full
import TransverseStability

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d : ℕ} {J h β βc κ : ℝ}

theorem necessary_classical (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hr : GapRelaxation (uInfinity d J h β)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 :=
  necessary hd hJ hb (le_refl (0:ℝ)) ((finite_volume_equivalences J h β 0 hd hJ hb le_rfl).1.mp hr)

theorem torus (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → ENNReal.ofReal β < criticalBeta d J →
      MOResetConditions d J 0 β → MeanRelaxation (phaseMean d J 0 β)) :
    ExtendedTorus d J h β κ :=
  cut_extended hd hJ hb hk (fun _ h => cut hJ.le h) hc hm hz

theorem torus_finite (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 2 ≤ d → IsGLB (orderedSet d J) βc)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) := by
  have he := finite_volume_equivalences J h β κ hd hJ.le hb hk
  exact ⟨⟨point_classical_relaxation hd J h β βc hJ hb hp hm hz,fun hq =>
    necessary_finite hd hJ.le hb hk hc (he.1.mp hq)⟩,
    he.1,he.2,fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩

/-- The positive-dephasing transverse family transfers back through the classical condition. -/
theorem necessary_transverse {p : ℝ} [Weighted.Bath p]
    (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hα : 0 < Weighted.dephasingRate d J h β κ)
    (hp : HasPolyTime d (Weighted.gibbsHalfTime d J h β κ)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 :=
  necessary_classical hd hJ.le hb
    ((Weighted.positive_bath hd J h β κ hJ hb hk hα).dynamical.1.mpr hp)

end
end IsingStability.Stopped.Susc.Free.SL
