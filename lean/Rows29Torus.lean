import Rows29Corollary

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d : ℕ} {J h β κ : ℝ}

theorem chain82 (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ) : AllRegionDecay 1 J 0 β κ := by
  apply direct_82 J 0 β κ hJ hb hk 1
  unfold influenceRate
  simpa using sub_pos.mpr (influence_line_lt_one J β hJ.le hb)

theorem sharp82 (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : ENNReal.ofReal β < criticalBeta d J)
    (bd : 0 < β → influenceRate d J h β ≤ 0 → BDInput) : AllRegionDecay d J h β κ := by
  rcases lt_or_ge 0 (influenceRate d J h β) with hi|hi
  · exact direct_82 J h β κ hJ hb hk d hi
  exact corollary82 hJ hb hk he (fun hp => bd hp hi)

theorem weighted_below {p : ℝ} [Weighted.Bath p]
    (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hα : 0 < Weighted.dephasingRate d J h β κ)
    (he : ENNReal.ofReal β < criticalBeta d J) (bd : 0 < β → BDInput) :
    Weighted.StableForAllBudgets d J h β κ := by
  have hw := Weighted.positive_bath hd J h β κ hJ hb hk hα
  exact hw.upgrade.mp (hw.dynamical.1.mp (subcritical_gap hd hJ hb he bd))

variable (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (bd : 0 < β → ENNReal.ofReal β < criticalBeta d J → influenceRate d J h β ≤ 0 → BDInput)
    (hc : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → MOResetConditions d J h β →
      MOWeakMixing d J h β → MeanRelaxation (phaseMean d J h β))
include hd hJ hb hk bd hc hm

theorem split_torus : ExtendedTorus d J h β κ := by
  have hv := finite_volume_equivalences J h β κ hd hJ.le hb hk
  refine ⟨⟨?_, necessary_classical hd hJ.le hb⟩,hv.1,hv.2,
    fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩
  intro hr
  rcases hb.eq_or_lt with hz|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ.le
  rcases lt_or_ge (ENNReal.ofReal β) (criticalBeta d J) with he|he
  · exact (torus_relaxation_iff_stability hd J h β hJ.le hb κ hk).mpr
      ((sharp82 hJ hb hk he (fun ht => bd ht he)).stability hJ hb hk hd)
  have hh := hr.resolve_left he.not_gt
  exact phase_mean_relaxation hd J h β hJ.le hb
    (hm hp he hh (phase_reset_conditions J h β d hJ.le hb)
      (point_weak_mixing J h β (hc hp he hh)))

theorem real_torus :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) := by
  have hv := split_torus hd hJ hb hk bd hc hm
  refine ⟨⟨?_,fun hg => Pei.sharp_region hd hJ hb hk (hv.2.1.mp hg)⟩,hv.2⟩
  intro hr
  apply hv.1.mp
  rcases hr with h1|ht|hh
  · subst d
    exact Or.inl (by rw [critical_chain hJ.le]; exact ENNReal.ofReal_lt_top)
  · left
    by_contra! hn
    exact ht.not_ge (excluded_glb hb hn).2
  exact Or.inr hh

end
end IsingStability.Stopped.Susc.Free.SL
