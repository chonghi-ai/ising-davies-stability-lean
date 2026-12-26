import Free26Coupling
import Free26Compare

/-! # A single critical susceptibility hypothesis handles every excluded zero-field temperature -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

variable {d : ℕ} {J h β βc κ : ℝ}

def Critical (d : ℕ) (J βc : ℝ) := ¬Summable (G (d := d) (βc*J))

theorem critical_static (hJ : 0 ≤ J) (hc : 0 ≤ βc) (hb : βc ≤ β)
    (hu : Critical d J βc) : StaticInput d J β :=
  nonsummable_static (mul_nonneg (hc.trans hb) hJ)
    (nonsummable_mono (mul_nonneg hc hJ) (mul_le_mul_of_nonneg_right hb hJ) hu)

theorem critical_gap (hJ : 0 ≤ J) (hc : 0 ≤ βc) (hb : βc ≤ β)
    (hu : Critical d J βc) : ArbitrarilySmallGap d (β*J) :=
  static_gap (critical_static hJ hc hb hu)

theorem critical_region (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (hc : 0 ≤ βc)
    (hu : 2 ≤ d → h = 0 → βc ≤ β → Critical d J βc)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc :=
  static_region hd J h β βc κ hJ hb hk
    (fun h₂ hh he => critical_static hJ hc he.ge (hu h₂ hh he.ge))
    (fun h₂ hh he => Or.inr (critical_static hJ hc he.le (hu h₂ hh he.le))) hp

theorem critical_torus (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (hc : 0 ≤ βc)
    (hu : 2 ≤ d → h = 0 → βc ≤ β → Critical d J βc)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < βc → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  static_full_torus hd J h β βc κ hJ hb hk
    (fun h₂ hh he => static_blocks (critical_static hJ.le hc he (hu h₂ hh he))) hp hm hz

/-- A necessary static consequence at the actual coupling. -/
theorem polylog_summable (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : HasPolyTime d (gibbsHalfTime d J 0 β κ)) : Summable (G (d := d) (β*J)) := by
  by_contra hu
  obtain ⟨c,hc,h⟩ := polylog_uniform_gap hd J β κ hJ hb hk hp
  obtain ⟨L,hl,hh⟩ := nonsummable_gap (mul_nonneg hb hJ) hu c hc
  exact hh.not_ge (h L hl)

end Susc.Free
end
end IsingStability.Stopped
