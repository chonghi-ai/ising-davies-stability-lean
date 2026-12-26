import FullTorus

/-! # Theorem 1.1 with inputs restricted to one parameter point
An unbounded subsequence of spectral upper bounds at one coupling suffices.
The two MO assumptions below refer to the internal limits of the two means.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

def SparseGapUpper (d : ℕ) (K : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ L : ℕ in atTop,
    mswSpectralGap d L K ≤ C * (Real.log L / L)^2

def PointCDR (d : ℕ) (K H : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ r : ℕ in atTop,
    cubeSpread d K H 1 r ≤ C * Real.exp (-c*(2*(r:ℝ)+1))

variable {d : ℕ}

theorem MSWInput.sparse {Kc K : ℝ} (hs : MSWInput d Kc) (h : Kc ≤ K) :
    SparseGapUpper d K := by
  obtain ⟨C,hC,N,hh⟩ := hs
  refine ⟨C,hC,?_⟩
  rw [frequently_atTop]
  intro b
  exact ⟨2*(b+N)+3,by omega,hh K h _ (by omega) (by omega) ⟨b+N+1,by omega⟩⟩

theorem CDRInput.point {K H : ℝ} (hc : CDRInput d) (hK : 0 < K) (hH : 0 < H) :
    PointCDR d K H := hc K H hK hH

theorem point_weak_mixing (J h β : ℝ) (hc : PointCDR d (β*J) |β*h|) :
    MOWeakMixing d J h β := by
  apply (mo_weak_iff_gibbs d J h β).mpr
  obtain ⟨C,c,hC,hc,he⟩ := hc
  simp only [cubeSpread_abs_scale] at he
  obtain ⟨D,hD,hf⟩ := odd_side_prefix _ _ _ hC he
  exact ⟨D,c,hD,hc,hf⟩

theorem sparse_gap_no_poly (J β κ : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hs : SparseGapUpper d (β*J)) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 β κ) := by
  obtain ⟨C,hC,hf⟩ := hs
  refine no_poly_of_frequent_slow _ (gibbs_half_pos d J 0 β κ hJ hb hk)
    (div_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num)) hC) ?_
  apply (hf.and_eventually (eventually_ge_atTop (3:ℕ))).mono
  intro L p
  have h := slow_of_spectral_bound d p.2 J β κ hJ hb hk hC p.1
  exact h.1.trans h.2

theorem point_rapid_requires_region (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hs : 2 ≤ d → h = 0 → βc ≤ β → SparseGapUpper d (β*J))
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc := by
  unfold IsingRegion
  by_contra! hn
  obtain ⟨hne,hle,hh⟩ := hn
  subst h
  exact sparse_gap_no_poly J β κ hJ hb hk (hs (by omega) rfl hle) hp

variable (hd : 0 < d) (J h β βc : ℝ) (hJ : 0 < J) (hb : 0 ≤ β)
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β))
include hd hJ hb hc hm hz

theorem point_classical_relaxation (hr : IsingRegion d h β βc) :
    GapRelaxation (uInfinity d J h β) := by
  rcases hb.eq_or_lt with he|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ.le
  by_cases hh : h = 0
  · subst h
    by_cases h₁ : d = 1
    · subst d
      exact chain_relaxation J β hJ.le hb
    exact phase_mean_relaxation hd J 0 β hJ.le hb
      (hz (by omega) rfl hp ((hr.resolve_left h₁).resolve_right (not_not.mpr rfl))
        (phase_reset_conditions J 0 β d hJ.le hb))
  exact phase_mean_relaxation hd J h β hJ.le hb
    (hm hp hh (phase_reset_conditions J h β d hJ.le hb) (point_weak_mixing J h β (hc hp hh)))

theorem point_full_torus (κ : ℝ) (hk : 0 ≤ κ)
    (hs : 2 ≤ d → h = 0 → βc ≤ β → SparseGapUpper d (β*J)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) := by
  have he := finite_volume_equivalences J h β κ hd hJ.le hb hk
  exact ⟨⟨point_classical_relaxation hd J h β βc hJ hb hc hm hz,fun hq =>
      point_rapid_requires_region hd J h β βc κ hJ.le hb hk hs (he.1.mp hq)⟩,
    he.1,he.2,fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩

end
end IsingStability.Stopped

/-! # A scalar clock bridge for the pointwise form of Theorem 1.1
The identification premise concerns only the half-difference of the two means.
No identification of the individual signed means or sample paths is assumed.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def halfContrast (m : Bool → ℝ → ℝ) (t : ℝ) : ℝ := (m true t - m false t) / 2

variable {d : ℕ} (hd : 0 < d) (J h β βc κ : ℝ) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hs : 2 ≤ d → h = 0 → βc ≤ β → SparseGapUpper d (β*J))
include hd hJ hb hk hc hs

theorem point_marked_full (m : Bool → ℝ → ℝ)
    (hg : MarkedClockInput d J h β (halfContrast m))
    (mw : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation m)
    (mz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation m) :
    FullTorusCharacterization d J h β βc κ (halfContrast m) := by
  refine full_torus_marked hd J h β βc κ hJ hb hk _ hg ?_
  have he := finite_volume_equivalences J h β κ hd hJ.le hb hk
  refine ⟨⟨?_,fun hq => point_rapid_requires_region hd J h β βc κ hJ.le hb hk hs (he.1.mp hq)⟩,
    he.1,he.2,fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩
  intro hr
  rcases hb.eq_or_lt with heq|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ.le
  by_cases hh : h = 0
  · subst h
    by_cases h₁ : d = 1
    · subst d
      exact chain_relaxation J β hJ.le hb
    exact marked_mean_relaxation hd J 0 β hJ.le hb m hg
      (mz (by omega) rfl hp ((hr.resolve_left h₁).resolve_right (not_not.mpr rfl))
        (phase_reset_conditions J 0 β d hJ.le hb))
  exact marked_mean_relaxation hd J h β hJ.le hb m hg
    (mw hp hh (phase_reset_conditions J h β d hJ.le hb) (point_weak_mixing J h β (hc hp hh)))

theorem point_full_of_process (M : Spin (PhaseSite d) → ℝ → ℝ)
    (hg : MarkedClockInput d J h β (halfContrast (fun a => M (fun _ => a))))
    (mw : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      UniformSpinEstimate M)
    (mz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      UniformSpinEstimate M) :
    FullTorusCharacterization d J h β βc κ (halfContrast (fun a => M (fun _ => a))) :=
  point_marked_full hd J h β βc κ hJ hb hk hc hs _ hg
    (fun p q r s => restrict_origin_estimate M (mw p q r s))
    (fun p q r s t => restrict_origin_estimate M (mz p q r s t))

end
end IsingStability.Stopped
