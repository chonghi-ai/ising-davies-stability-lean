import Wing30Field

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

open Susc.Free Susc.Free.SL
variable {d : ℕ} {J h β κ : ℝ}

theorem sub_chain (J h β : ℝ) (hJ : 0 < J) (hb : 0 ≤ β) :
    GapRelaxation (uInfinity 1 J h β) :=
  sub_gap one_pos hJ hb (by rw [critical_chain hJ.le]; exact ENNReal.ofReal_lt_top)

theorem zero_relax (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ GapRelaxation (uInfinity d J 0 β) :=
  (zero_poly hd hJ hb (le_refl (0:ℝ))).trans
    (finite_volume_equivalences J 0 β 0 hd hJ.le hb le_rfl).1.symm

variable (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
    (hc : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → MOResetConditions d J h β →
      MOWeakMixing d J h β → MeanRelaxation (phaseMean d J h β))
include hd hJ hb hc hm

theorem relaxation (hr : IsingRegion d h β (criticalBeta d J).toReal) :
    GapRelaxation (uInfinity d J h β) :=
  (real_torus hd hJ hb (le_refl (0:ℝ)) hc hm).1.mp hr

theorem weights (hk : 0 ≤ κ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hα : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) :
    @Weighted.BathConclusions p ⟨p,rfl,hp,hp'⟩ d J h β κ (2*κ + 2*min p (1-p)*rateFloor d J h β) ∧
    @Weighted.FullTorusCharacterization p ⟨p,rfl,hp,hp'⟩ d J h β (criticalBeta d J).toReal κ
      (uInfinity d J h β) := by
  let inst : Weighted.Bath p := ⟨p,rfl,hp,hp'⟩
  have hw := Weighted.corollary_65 hd J h β κ p hJ hb hk hp hp' hα
  exact ⟨hw,hw.main _ _ (real_torus hd hJ hb hk hc hm)⟩

end
end IsingStability.Stopped.Wing
