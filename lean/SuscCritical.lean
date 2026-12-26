import SuscCorr

/-! # Fixed-site limits, ordered and critical alternatives in the two directions of Theorem 1.1 -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


open Filter Topology
variable {d : ℕ} {J β : ℝ}

/-- No quantitative finite-size comparison or uniformity in the pair of sites. -/
theorem local_dominates {G : PhaseSite d → ℝ} {L : ℕ → ℕ}
    (e : ∀ n, PhaseSite d → TorusSite d (L n)) (hl : ∀ᶠ n in atTop, 3 ≤ L n)
    (hi : ∀ x y, x ≠ y → ∀ᶠ n in atTop, e n x ≠ e n y)
    (hc : ∀ x y, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      G (y-x) ≤ corr J β (e n x) (e n y) + δ) :
    Dominates d J β G := by
  intro B δ hδ
  have hxy (x y : ↥B) : ∀ᶠ n in atTop, (e n x = e n y → x.val = y.val) ∧
      G (y.val-x.val) ≤ corr J β (e n x) (e n y) + δ := by
    refine Filter.Eventually.and ?_ (hc x y δ hδ)
    by_cases h : x.val = y.val
    · exact Filter.Eventually.of_forall fun _ _ => h
    exact (hi x y h).mono fun _ hn he => False.elim (hn he)
  obtain ⟨n,hn,h⟩ := (hl.and (Filter.eventually_all.mpr fun x =>
    Filter.eventually_all.mpr fun y => hxy x y)).exists
  exact ⟨L n,hn,e n,fun x hx y hy => (h ⟨x,hx⟩ ⟨y,hy⟩).1,
    fun x hx y hy => (h ⟨x,hx⟩ ⟨y,hy⟩).2⟩

theorem static_region (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 2 ≤ d → h = 0 → β = βc → StaticInput d J β)
    (ho : 2 ≤ d → h = 0 → βc < β → Ordered d J β ∨ StaticInput d J β)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc := by
  apply gap_obstruction_region hd J h β βc κ hJ hb hk _ hp
  intro h₂ hh he
  rcases he.eq_or_lt with he|he
  · exact static_gap (hc h₂ hh he.symm)
  exact (ho h₂ hh he).elim (fun h => small_gap (ordered_blocks h)) static_gap

theorem static_full_torus (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hg : 2 ≤ d → h = 0 → βc ≤ β → BlockDiverges d J β)
    (hc : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  rate_free_full_torus hd J h β βc κ hJ hb hk (fun a b c => small_gap (hg a b c)) hc hm hz

end Susc
end
end IsingStability.Stopped

