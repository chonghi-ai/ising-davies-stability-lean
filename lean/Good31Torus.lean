import Good31CDR
import Good31Means
import Wing30Phase

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section
open Susc.Free Susc.Free.SL
variable {d : ℕ} {J h β κ : ℝ}

theorem nonzero_box (d : ℕ) (hJ : 0 ≤ J) (hp : 0 < β) (hh : h ≠ 0) : OneBox d J h β :=
  single (point_cdr d (mul_nonneg hp.le hJ) (abs_pos.mpr (mul_ne_zero hp.ne' hh)))

theorem nonzero (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hh : h ≠ 0) :
    GapRelaxation (uInfinity d J h β) := by
  rcases hb.eq_or_lt with hz|hp
  · subst β
    exact zero_beta_relaxation hd J h hJ
  exact relaxation hd hJ hb (nonzero_box d hJ hp hh)

theorem means (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hh : h ≠ 0) :
    MeanRelaxation (phaseMean d J h β) :=
  Censor.mean_of_gap hd hJ hb (nonzero hd hJ hb hh)

variable (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
include hd hJ hb

theorem split_torus (hk : 0 ≤ κ) : ExtendedTorus d J h β κ := by
  have hv := finite_volume_equivalences J h β κ hd hJ.le hb hk
  refine ⟨⟨?_, necessary_classical hd hJ.le hb⟩,hv.1,hv.2,
    fixed_range_iff_weighted J h β κ hd hJ.le hb hk⟩
  rintro (he|hh)
  · exact Wing.sub_gap hd hJ hb he
  exact nonzero hd hJ.le hb hh

theorem real_torus (hk : 0 ≤ κ) :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) := by
  have hv := split_torus (h := h) hd hJ hb hk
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

theorem weighted_full (hk : 0 ≤ κ) {p : ℝ} [Weighted.Bath p] (hα : 0 < Weighted.dephasingRate d J h β κ) :
    Weighted.FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) :=
  (Weighted.positive_bath hd J h β κ hJ hb hk hα).main _ _ (real_torus hd hJ hb hk)


theorem classical (hr : IsingRegion d h β (criticalBeta d J).toReal) :
    GapRelaxation (uInfinity d J h β) :=
  (real_torus hd hJ hb (le_refl (0:ℝ))).1.mp hr

theorem weights (hk : 0 ≤ κ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hα : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) :
    @Weighted.BathConclusions p ⟨p,rfl,hp,hp'⟩ d J h β κ (2*κ + 2*min p (1-p)*rateFloor d J h β) ∧
    @Weighted.FullTorusCharacterization p ⟨p,rfl,hp,hp'⟩ d J h β (criticalBeta d J).toReal κ
      (uInfinity d J h β) := by
  let inst : Weighted.Bath p := ⟨p,rfl,hp,hp'⟩
  have hw := Weighted.corollary_65 hd J h β κ p hJ hb hk hp hp' hα
  exact ⟨hw,hw.main _ _ (real_torus hd hJ hb hk)⟩

end
end IsingStability.Stopped.Good
