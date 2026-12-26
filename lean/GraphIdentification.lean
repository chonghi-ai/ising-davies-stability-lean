import MarkedLaw
import RangeConverse

/-!
# Identification from finite marginals of a graphical construction

No coupling estimate is assumed. The input only describes the clock
law and the legal responses in finite windows. This implication does
not construct an infinite probability space of marked clocks.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd hJ hβ

theorem window_comparison (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (y : ℝ)
    (hw : let b := 2*R+3
          let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
          let p := torusProb (d := d) (b := b) J h β
          MarkedWindow (heatThresholds p) p (torusDepth x) (R+1) x t y) :
    |y - uTorus d (2*R+3) (by omega) J h β t| ≤
      speedTerm d (R+1) t / (↑(2*d) : ℝ) := by
  let b := 2*R+3
  let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
  let p := torusProb (d := d) (b := b) J h β
  refine marked_window_compare (heatThresholds p) p (torusDepth x) (R+1) x t y hw ht
    (Nat.succ_pos _) (heatThresholds_bounds p (torusProb_mem J h β)) (heatThresholds_one p)
    torusNbr (2*d) (by positivity) (fun i => (torusNbr_card (by unfold b; omega) i).le)
    (torusDepth_step x) ?_ (torusDepth_self x) (heatThresholds_mem p)
    (torusProb_mono J h β hJ hβ)
  intro i σ τ ha
  have he : (∑ j ∈ torusNbr i, spinSign (σ j)) = ∑ j ∈ torusNbr i, spinSign (τ j) :=
    Finset.sum_congr rfl fun j hj => congrArg spinSign (ha j hj)
  simp only [p,torusProb,graphField,he]

theorem window_limit (t : ℝ) (ht : 0 ≤ t) (f : ℕ → ℝ)
    (hf : ∀ R : ℕ, 1 ≤ R →
          let b := 2*R+3
          let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
          let p := torusProb (d := d) (b := b) J h β
          MarkedWindow (heatThresholds p) p (torusDepth x) (R+1) x t (f R)) :
    Tendsto f atTop (𝓝 (uInfinity d J h β t)) := by
  have hs : Tendsto (fun R : ℕ => 2*R+3) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+3 by omega) tendsto_id
  have hc := (torus_limit hd J h β hJ hβ t ht).2.comp hs
  have he := ((speedTerm_tendsto_zero d t).comp (tendsto_add_atTop_nat 1)).div_const
    (↑(2*d) : ℝ)
  rw [zero_div] at he
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hr := half_pos hε
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1:ℕ),he.eventually (gt_mem_nhds hr),
    hc.eventually (Metric.ball_mem_nhds _ hr)] with R hR h1 h2
  have hv : dist (f R) (sideGap d J h β t (2*R+3)) < ε/2 := by
    rw [Real.dist_eq,sideGap_eq _ _ _ _ _ _ (by omega)]
    exact (window_comparison hd J h β hJ hβ t ht R _ (hf R hR)).trans_lt h1
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hv (Metric.mem_ball.mp h2)).trans_eq
    (add_halves _))

variable (g : ℝ → ℝ) (hg : MarkedClockInput d J h β g)
include hg

theorem marked_identification (t : ℝ) (ht : 0 ≤ t) :
    g t = uInfinity d J h β t :=
  tendsto_nhds_unique tendsto_const_nhds
    (window_limit hd J h β hJ hβ t ht (fun _ => g t) (hg t ht))

theorem marked_fixed_time (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - g t| ≤ speedTheta d R t ∧
    Tendsto (sideGap d J h β t) atTop (𝓝 (g t)) := by
  rw [marked_identification hd J h β hJ hβ g hg t ht]
  exact ⟨fixed_time_comparison hd J h β hJ hβ t ht R hR b hb,
    (torus_limit hd J h β hJ hβ t ht).2⟩

theorem marked_relaxation_iff_stable (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation g ↔ StableForAllBudgets d J h β κ := by
  rw [← torus_relaxation_iff_stability hd J h β hJ hβ κ hk]
  unfold GapRelaxation
  constructor <;> rintro ⟨C,c,hC,hc,he⟩ <;> refine ⟨C,c,hC,hc,fun t ht => ?_⟩
  · rw [← marked_identification hd J h β hJ hβ g hg t ht]
    exact he t ht
  · rw [marked_identification hd J h β hJ hβ g hg t ht]
    exact he t ht

theorem marked_stability (κ : ℝ) (hk : 0 ≤ κ) (he : GapRelaxation g) :
    StableForAllBudgets d J h β κ :=
  (marked_relaxation_iff_stable hd J h β hJ hβ g hg κ hk).mp he

end
end IsingStability.Stopped

