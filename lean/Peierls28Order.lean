import Peierls28Sum
import Peierls28Lift
import Cut27Torus

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {d : ℕ} {J h β κ : ℝ}

theorem uniform_bound (hd : 2 ≤ d) (hK : Real.log 8 ≤ 2*(β*J))
    (m : ℕ) : 2/9 ≤ boxPlus d J β m :=
  (planar_bound J β hK m).trans (planar_lift hd J β (log_nonneg hK) m)

theorem magnetization (hd : 2 ≤ d) (hK : Real.log 8 ≤ 2*(β*J)) :
    2/9 ≤ slabMStar d J β :=
  le_ciInf (uniform_bound hd hK)

theorem explicit_order (hd : 2 ≤ d) (hJ : 0 < J) :
    Real.log 8 / (2*J) ∈ orderedSet d J := by
  have hK : Real.log 8 ≤ 2 * ((Real.log 8 / (2*J))*J) := by
    apply le_of_eq
    field_simp
  exact ⟨div_nonneg (Real.log_nonneg (by norm_num)) (by positivity),
    lt_of_lt_of_le (by norm_num) (magnetization hd hK)⟩

theorem upper_bound (hd : 2 ≤ d) (hJ : 0 < J) :
    criticalBeta d J ≤ ENNReal.ofReal (Real.log 8 / (2*J)) :=
  sInf_le (Set.mem_image_of_mem _ (explicit_order hd hJ))

theorem finite (hd : 2 ≤ d) (hJ : 0 < J) :
    criticalBeta d J ≠ ⊤ :=
  ((upper_bound hd hJ).trans_lt ENNReal.ofReal_lt_top).ne

theorem real_critical (hd : 2 ≤ d) (hJ : 0 < J) :
    IsGLB (orderedSet d J) (criticalBeta d J).toReal :=
  criticalBeta_glb (finite hd hJ)

theorem sharp_region (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    IsingRegion d h β (criticalBeta d J).toReal :=
  necessary_finite hd hJ.le hb hk (fun hd' => real_critical hd' hJ) hp

theorem finite_torus (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < (criticalBeta d J).toReal → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) :=
  torus_finite hd hJ hb hk (fun hd' => real_critical hd' hJ) hp hm hz

end Susc.Free.Pei
end
end IsingStability.Stopped
