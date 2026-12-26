import Rows29Equiv
import Ghost29
import Sharp29
import Cut27Necessity

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d L r : ℕ} {S : Finset (PhaseSite d)} {J h β κ β' : ℝ}

theorem below_shape (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) : Contracting d (β*J) := by
  obtain ⟨_,_,_,hi,hs,hn,hc⟩ := FK.sharp hJ hb he
  exact ghost_to_phi (mul_nonneg hb hJ.le) hi hs hn hc

theorem below_sum (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) : Summable (G (d := d) (β*J)) :=
  summable_of_shape (mul_nonneg hb hJ.le) (below_shape hJ hb he)

theorem below_test (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) :
    ∀ᶠ r in atTop, test d r (β*J) < 1 :=
  test_eventual (mul_nonneg hb hJ.le) (below_sum hJ hb he)

theorem phase_sum (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ Summable (G (d := d) (β*J)) :=
  ⟨below_sum hJ hb,below_of_summable hJ.le hb⟩

theorem phase_shape (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ Contracting d (β*J) :=
  ⟨below_shape hJ hb,fun h => below_of_summable hJ.le hb (summable_of_shape (mul_nonneg hb hJ.le) h)⟩

theorem phase_test (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ ∃ r, test d r (β*J) < 1 :=
  (phase_sum hJ hb).trans (iff_test (mul_nonneg hb hJ.le))

theorem phase_chi (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ ChiBound d J β :=
  (phase_sum hJ hb).trans (iff_chi (mul_nonneg hb hJ.le))

theorem phase_sparse (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ SparseChi d J β :=
  (phase_chi hJ hb).trans (iff_sparse (mul_nonneg hb hJ.le)).symm

theorem chi_diverges (hJ : 0 < J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) : Tendsto (fun L => chi d L J β) atTop atTop := by
  apply tendsto_atTop.mpr
  intro X
  by_contra! hh
  apply he.not_gt
  exact (phase_sparse hJ hb).mpr ⟨X,hh.mono (fun _ h => h.le)⟩

end
end IsingStability.Stopped.Susc.Free.SL
