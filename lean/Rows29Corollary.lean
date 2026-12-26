import Rows29Power
import Rows29Sharp
import Rows29Decay
import Peierls28Order

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d : ℕ} {J h β κ : ℝ}

theorem corollary82 (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : ENNReal.ofReal β < criticalBeta d J)
    (bd : 0 < β → BDInput) : AllRegionDecay d J h β κ := by
  rcases hb.eq_or_lt with hz|hp
  · subst β
    exact zero_beta_82 J h κ hJ hk d
  exact decay_of_sum hJ hb hk (below_sum hJ hb he) (bd hp)

theorem subcritical_stability (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : ENNReal.ofReal β < criticalBeta d J) (bd : 0 < β → BDInput) :
    StableForAllBudgets d J h β κ :=
  (corollary82 hJ hb hk he bd).stability hJ hb hk hd

theorem zero_phase_iff (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
    (hk : 0 ≤ κ) (bd : 0 < β → BDInput) :
    ENNReal.ofReal β < criticalBeta d J ↔ AllRegionDecay d J 0 β κ :=
  ⟨fun he => corollary82 hJ hb hk he bd,fun hD =>
    (necessary_stable hd hJ.le hb hk (hD.stability hJ hb hk hd)).resolve_right
      (not_not.mpr rfl)⟩

theorem subcritical_gap (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) (bd : 0 < β → BDInput) :
    GapRelaxation (uInfinity d J h β) :=
  (torus_relaxation_iff_stability hd J h β hJ.le hb 0 le_rfl).mpr
    (subcritical_stability hd hJ hb le_rfl he bd)

theorem below_geometric (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) :
    ∃ r : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∀ z : PhaseSite d, ∀ i : Fin d, ∀ n : ℕ, n*(d*r+1) ≤ (z i).natAbs → G (β*J) z ≤ q^n) ∧
      (∀ L : ℕ, 3 ≤ L → 2*r+1 < L → ∀ i j : TorusSite d L, ∀ n : ℕ,
        n*(d*r+1) ≤ torusDepth i j → pair (β*J) (periodic d L) i j ≤ q^n) := by
  obtain ⟨S,h0,h⟩ := below_shape hJ hb he
  obtain ⟨r,hr⟩ := ((cubes_exhaust d).eventually (eventually_ge_atTop S)).exists
  have hK := mul_nonneg hb hJ.le
  exact ⟨r,_,phi_nonneg hK S,h,fun z i _ => free_power hK hr h0 z i,
    fun _ hl ht i j _ => pair_power hl ht hK hr h0 i j⟩

end
end IsingStability.Stopped.Susc.Free.SL
