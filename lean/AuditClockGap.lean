import PhaseSlice

/-! # A rate-free spectral obstruction. The polylogarithmic upgrade forces a uniform gap. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

/-- No fixed rate of convergence, parity condition or explicit subsequence is required. -/
def ArbitrarilySmallGap (d : ℕ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 3 ≤ L ∧ mswSpectralGap d L K < ε

variable {d : ℕ}

theorem arbitrary_gap_tail_iff (d : ℕ) (J β : ℝ) :
    ArbitrarilySmallGap d (β*J) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ L : ℕ in atTop, mswSpectralGap d L (β*J) < ε := by
  constructor
  · intro h ε he
    rw [frequently_atTop]
    intro N
    induction N generalizing ε with
    | zero =>
      obtain ⟨L,_,hL⟩ := h ε he
      exact ⟨L,Nat.zero_le _,hL⟩
    | succ n ih =>
      by_cases hn : 3 ≤ n
      · have hg := (msw_gap_eigen d hn J β).1
        obtain ⟨L,hl,hh⟩ := ih _ (lt_min he hg)
        have hne : n ≠ L := by
          rintro rfl
          exact lt_irrefl _ (lt_min_iff.mp hh).2
        exact ⟨L,Nat.succ_le_of_lt (lt_of_le_of_ne hl hne),(lt_min_iff.mp hh).1⟩
      obtain ⟨L,hl,hL⟩ := h ε he
      exact ⟨L,by omega,hL⟩
  intro h ε he
  exact (frequently_atTop.mp (h ε he)) 3

theorem SparseGapUpper.arbitrary {K : ℝ} (h : SparseGapUpper d K) :
    ArbitrarilySmallGap d K := by
  obtain ⟨C,_,hf⟩ := h
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero, pow_one] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht : Tendsto (fun n : ℕ => C * (Real.log (n:ℝ) / (n:ℝ))^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (hl.pow 2)
  intro ε he
  obtain ⟨L,hL,h3,hc⟩ := (hf.and_eventually
    ((eventually_ge_atTop (3:ℕ)).and (ht.eventually (gt_mem_nhds he)))).exists
  exact ⟨L,h3,hL.trans_lt hc⟩

theorem exponent_comparison {a c B : ℝ} (hb : 0 ≤ B)
    (he : ∀ t : ℝ, 0 ≤ t → Real.exp (-a*t) ≤ B * Real.exp (-c*t)) : c ≤ a := by
  by_contra! h
  let t := (B+1)/(c-a)
  have hc : 0 < c-a := sub_pos.mpr h
  have ht : 0 ≤ t := by unfold t; positivity
  have ho : (c-a)*t = B+1 := mul_div_cancel₀ _ hc.ne'
  have hu : Real.exp ((c-a)*t) ≤ B := by
    rw [show (c-a)*t = -a*t - (-c*t) by ring,Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    exact he t ht
  rw [ho] at hu
  linarith only [hu,Real.add_one_le_exp (B+1)]

theorem size_rate_le_gap {L : ℕ} (hl : 3 ≤ L) (J β κ H c : ℝ) (hk : 0 ≤ κ)
    (hH : 0 ≤ H) (hs : SizeEstimate d L J 0 β κ H 0 c) :
    c ≤ mswSpectralGap d L (β*J) := by
  obtain ⟨_,_,hu,hm⟩ := empty_family_mixing J 0 β κ H c hH hs
  rw [← hu _ (gibbs_stationary hl J 0 β κ hk)] at hm
  exact exponent_comparison (B := 8 * ((L^d : ℕ) : ℝ)) (by positivity)
    (fun t ht => (msw_distance d hl J β κ t hk ht).trans (hm t ht))

theorem polylog_uniform_gap (hd : 0 < d) (J β κ : ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : HasPolyTime d (gibbsHalfTime d J 0 β κ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 3 ≤ L → c ≤ mswSpectralGap d L (β*J) := by
  obtain ⟨_,c,hε,hc,h⟩ := (polylog_mixing_iff_stable hd J 0 β κ hJ hb hk).mp hp 1 zero_lt_one
  exact ⟨c,hc,fun L hl =>
    size_rate_le_gap hl J β κ 1 c hk zero_le_one (h L hl 0 le_rfl hε.le)⟩

theorem gap_obstruction_region (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hg : 2 ≤ d → h = 0 → βc ≤ β → ArbitrarilySmallGap d (β*J))
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc := by
  unfold IsingRegion
  by_contra! hn
  obtain ⟨hne,hle,hh⟩ := hn
  subst h
  obtain ⟨c,hc,hu⟩ := polylog_uniform_gap hd J β κ hJ hb hk hp
  obtain ⟨L,hl,hs⟩ := hg (by omega) rfl hle c hc
  exact hs.not_ge (hu L hl)

theorem rate_free_full_torus (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hg : 2 ≤ d → h = 0 → βc ≤ β → ArbitrarilySmallGap d (β*J))
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) := by
  have he := finite_volume_equivalences J h β κ hd hJ.le hb hk
  exact ⟨⟨point_classical_relaxation hd J h β βc hJ hb hc hm hz,fun hq =>
      gap_obstruction_region hd J h β βc κ hJ.le hb hk hg (he.1.mp hq)⟩,
    he.1,he.2,fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩

end
end IsingStability.Stopped
