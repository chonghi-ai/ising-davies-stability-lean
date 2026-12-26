import Plus27Inf

/-! # Dynamical necessity for the actual extended-real infimum -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d : ℕ} {J h β κ βc : ℝ}

theorem polylog_below (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (hp : HasPolyTime d (gibbsHalfTime d J 0 β κ)) : ENNReal.ofReal β < criticalBeta d J := by
  by_contra! he
  obtain ⟨c,hc,hu⟩ := polylog_uniform_gap hd J β κ hJ hb hk hp
  obtain ⟨L,hl,hL⟩ := static_gap (excluded_static hJ hb hf he) c hc
  exact hL.not_ge (hu L hl)

theorem cut_region (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 := by
  by_cases hh : h = 0
  · subst h
    exact Or.inl (polylog_below hd hJ hb hk hf hp)
  exact Or.inr hh

theorem finite_region (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : IsGLB (orderedSet d J) βc)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc :=
  critical_region hd J h β βc κ hJ hb hk (beta_nonneg hc)
    (fun _ _ _ => glb_critical hJ hc hf) hp

theorem cut_torus (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : IsGLB (orderedSet d J) βc)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  critical_torus hd J h β βc κ hJ hb hk (beta_nonneg hc)
    (fun _ _ _ => glb_critical hJ.le hc hf) hp hm hz

theorem criticalBeta_pos (hd : 0 < d) (hJ : 0 ≤ J) (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b) :
    0 < criticalBeta d J := by
  have hp := (finite_volume_equivalences J 0 0 0 hd hJ le_rfl le_rfl).1.mp
    (zero_beta_relaxation hd J 0 hJ)
  simpa using polylog_below hd hJ le_rfl le_rfl hf hp

theorem criticalBeta_chain (hJ : 0 ≤ J) (hf : ∀ b : ℝ, 0 ≤ b → Cut 1 J b) :
    criticalBeta 1 J = ⊤ := by
  by_contra hn
  let c := (criticalBeta 1 J).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hp := (finite_volume_equivalences J 0 c 0 (show 0 < 1 by decide) hJ hc le_rfl).1.mp
    (chain_relaxation J c hJ hc)
  exact (polylog_below (by decide) hJ hc le_rfl hf hp).ne (ENNReal.ofReal_toReal hn)

end Susc.Free.SL
end
end IsingStability.Stopped
