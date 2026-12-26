import TorusPair
import ThermoEquivalence

/-!
# The torus-limit formulation of Lemma 6.1 and Corollary 6.2
All hypotheses about comparisons of finite systems are discharged here.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd hJ hβ

theorem torus_limit (t : ℝ) (ht : 0 ≤ t) :
    CauchySeq (sideGap d J h β t) ∧
    Tendsto (sideGap d J h β t) atTop (𝓝 (uInfinity d J h β t)) :=
  let hp := torus_pair_comparison hd J h β hJ hβ
  ⟨sideGap_cauchy hp t ht,sideGap_tendsto hp t ht⟩

theorem torus_uniform_limit (T : ℝ) :
    TendstoUniformlyOn (fun b t => sideGap d J h β t b)
      (uInfinity d J h β) atTop (Set.Icc 0 T) ∧
    ContinuousOn (uInfinity d J h β) (Set.Ici 0) :=
  let hp := torus_pair_comparison hd J h β hJ hβ
  ⟨sideGap_uniform hp T,uInfinity_continuousOn hp⟩

theorem fixed_time_comparison (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - uInfinity d J h β t| ≤ speedTheta d R t :=
  uInfinity_theta (torus_pair_comparison hd J h β hJ hβ) t ht R hR b hb

theorem fixed_time_improved (t : ℝ) (ht : 0 ≤ t) (R k : ℕ)
    (hk : 1 ≤ k) (hkR : k ≤ R+1) (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - uInfinity d J h β t| ≤
      speedTerm d k t / (↑(2*d) : ℝ) := by
  apply le_of_tendsto (tendsto_const_nhds.sub (torus_limit hd J h β hJ hβ t ht).2).abs
  filter_upwards [eventually_ge_atTop (2*R+3)] with c hc
  rw [sideGap_eq _ _ _ _ _ c (by omega)]
  exact pair_clock_bound hd J h β hJ hβ t ht R k hk hkR hb hc

theorem fixed_time_extra (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - uInfinity d J h β t| ≤
      (2*(d:ℝ))^R * t^(R+1) / ((R+1).factorial:ℝ) := by
  refine (fixed_time_improved hd J h β hJ hβ t ht R (R+1) (by omega) le_rfl b hb).trans_eq ?_
  rw [speedTerm, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_succ (2*(d:ℝ))]
  field_simp

theorem sparse_time_iff_relaxation :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      4*(2*(shortSlope d 1:ℝ))^d * (n:ℝ)^d * uInfinity d J h β n ≤ 1) ↔
    GapRelaxation (uInfinity d J h β) :=
  sparse_time_iff_exponential hd J h β hJ hβ (torus_pair_comparison hd J h β hJ hβ)

variable (κ : ℝ) (hk : 0 ≤ κ)
include hk

theorem torus_relaxation_iff_stability :
    GapRelaxation (uInfinity d J h β) ↔ StableForAllBudgets d J h β κ :=
  limit_relaxation_iff_stable hd J h β κ hk (torus_pair_comparison hd J h β hJ hβ) hJ hβ

theorem stability_of_classical_relaxation (he : GapRelaxation (uInfinity d J h β)) :
    StableForAllBudgets d J h β κ :=
  (torus_relaxation_iff_stability hd J h β hJ hβ κ hk).mp he

theorem torus_power_iff_stability :
    Tendsto (fun n : ℕ => (n:ℝ)^d * uInfinity d J h β n) atTop (𝓝 0) ↔
      StableForAllBudgets d J h β κ :=
  power_decay_iff_stable hd J h β κ hJ hβ hk (torus_pair_comparison hd J h β hJ hβ)

end
end IsingStability.Stopped

