import SpinEquation
import GraphIdentification

/-!
# The first case of Proposition 6.3

At zero inverse temperature the spin observables are eigenfunctions.
The finite-side formula is uniform down to side three.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d b : ℕ}

theorem uInfinity_of_constant_sides (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J)
    (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) (r : ℝ)
    (he : ∀ b (hb : 3 ≤ b), uTorus d b hb J h β t = r) :
    uInfinity d J h β t = r := by
  apply tendsto_nhds_unique_of_eventuallyEq (torus_limit hd J h β hJ hβ t ht).2
    (tendsto_const_nhds (x := r))
  filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
  exact (sideGap_eq d J h β t b hb).trans (he b hb)

theorem heatQ_zero_beta (J h : ℝ) (i : TorusSite d b) :
    heatQ (torusProb J h 0) (spinObs i) = -spinObs i := by
  funext σ
  rw [heatQ_spin,torusProb,isingProb_tanh,Pi.neg_apply]
  norm_num

theorem uTorus_zero_beta (d : ℕ) (hb : 3 ≤ b) (J h t : ℝ) :
    uTorus d b hb J h 0 t = Real.exp (-t) := by
  rw [show -t = -(1:ℝ)*t by ring]
  refine spin_rate_solution _ _ (uTorus_zero _ _ hb _ _ _) ?_ t
  intro s
  let i : TorusSite d b := fun _ => ⟨0,by omega⟩
  apply (spinContrast_deriv (torusProb J h 0) (spinObs i) s).congr_deriv
  rw [heatQ_zero_beta, map_neg, neg_one_mul]
  rfl

theorem uInfinity_zero_beta (hd : 0 < d) (J h : ℝ) (hJ : 0 ≤ J)
    (t : ℝ) (ht : 0 ≤ t) :
    uInfinity d J h 0 t = Real.exp (-t) :=
  uInfinity_of_constant_sides hd J h 0 hJ le_rfl t ht _
    (fun _ hb => uTorus_zero_beta d hb J h t)

theorem zero_beta_relaxation (hd : 0 < d) (J h : ℝ) (hJ : 0 ≤ J) :
    GapRelaxation (uInfinity d J h 0) := by
  refine ⟨1,1,one_pos,one_pos,fun t ht => ?_⟩
  rw [uInfinity_zero_beta hd J h hJ t ht,neg_one_mul,one_mul]

theorem zero_beta_stability (hd : 0 < d) (J h κ : ℝ) (hJ : 0 ≤ J) (hk : 0 ≤ κ) :
    StableForAllBudgets d J h 0 κ :=
  stability_of_classical_relaxation hd J h 0 hJ le_rfl κ hk (zero_beta_relaxation hd J h hJ)

theorem zero_beta_marked (hd : 0 < d) (J h : ℝ) (hJ : 0 ≤ J)
    (g : ℝ → ℝ) (hg : MarkedClockInput d J h 0 g) (t : ℝ) (ht : 0 ≤ t) :
    g t = Real.exp (-t) :=
  (marked_identification hd J h 0 hJ le_rfl g hg t ht).trans
    (uInfinity_zero_beta hd J h hJ t ht)

end
end IsingStability.Stopped

