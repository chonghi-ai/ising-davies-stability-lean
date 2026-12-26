import SequenceTest
import TimeRatio
import ClassicalUpgrade

/-!
# A sufficient test on arbitrary unbounded sets of sides

At one auxiliary budget H, a strict positive margin in the ratio
τ(b) log(b) / b is enough. Specializing to zero perturbation gives
logarithmic mixing on every side. Hence the final conclusion is
valid at every budget. No monotonicity in b is assumed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def timeRatio (τ : ℕ → ℝ) (b : ℕ) : ℝ :=
  τ b * Real.log (b:ℝ) / (b:ℝ)

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hd hJ hβ hk

theorem sparse_time_upgrade (τ : ℕ → ℝ) (hτ : HeatDecay d J h β τ)
    (H : ℝ) (hH : 0 < H) (r : ℝ) (hr : 0 < r)
    (hm : 2 * (shortSlope d H : ℝ) * (d:ℝ) * r < Real.log 2)
    (hf : ∃ᶠ b in atTop, timeRatio τ b ≤ r) :
    StableForAllBudgets d J h β κ := by
  have hw := witness_of_frequent_sides J h β κ H hk τ hτ hd hH r hr hm hf
  exact stability_from_one_budget hd J h β κ hJ hβ hk H hH
    (stability_of_witness hd J h β κ H hJ hβ hk hH hw)

theorem upgrade_on_subsequence (τ : ℕ → ℝ) (hτ : HeatDecay d J h β τ)
    (H : ℝ) (hH : 0 < H) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (hgap : Tendsto (fun n : ℕ => Real.log 2 * (n:ℝ) / u n -
      (d:ℝ) * Real.log (n:ℝ)) atTop atTop)
    (hs : GoodSides (shortSlope d H) τ u) :
    StableForAllBudgets d J h β κ := by
  have hw := witness_of_gap J h β κ H hk τ hτ hH u hp hgap hs
  exact stability_from_one_budget hd J h β κ hJ hβ hk H hH
    (stability_of_witness hd J h β κ H hJ hβ hk hH hw)

theorem stable_ratios (hs : StableForAllBudgets d J h β κ) :
    Tendsto (timeRatio (gibbsHalfTime d J h β κ)) atTop (𝓝 0) ∧
    Tendsto (timeRatio (classicalQuarterTime d J h β)) atTop (𝓝 0) :=
  ⟨log_time_ratio _ (quantum_heat_decay d J h β κ hJ hβ hk).positive
      ((log_mixing_iff_stable hd J h β κ hJ hβ hk).mpr hs),
    log_time_ratio _ (classical_heat_decay d J h β hJ hβ).positive
      ((classical_log_iff_stable hd J h β κ hJ hβ hk).mpr hs)⟩

variable (H : ℝ) (hH : 0 < H) (r : ℝ) (hr : 0 < r)
  (hm : 2 * (shortSlope d H : ℝ) * (d:ℝ) * r < Real.log 2)

include hH hr hm

theorem sparse_quantum_iff :
    (∃ᶠ b in atTop, timeRatio (gibbsHalfTime d J h β κ) b ≤ r) ↔
      StableForAllBudgets d J h β κ := by
  refine ⟨sparse_time_upgrade hd J h β κ hJ hβ hk _
    (quantum_heat_decay d J h β κ hJ hβ hk) H hH r hr hm,fun hs => ?_⟩
  exact (((stable_ratios hd J h β κ hJ hβ hk hs).1.eventually (gt_mem_nhds hr)).mono
    fun _ h => h.le).frequently

theorem sparse_classical_iff :
    (∃ᶠ b in atTop, timeRatio (classicalQuarterTime d J h β) b ≤ r) ↔
      StableForAllBudgets d J h β κ := by
  refine ⟨sparse_time_upgrade hd J h β κ hJ hβ hk _
    (classical_heat_decay d J h β hJ hβ) H hH r hr hm,fun hs => ?_⟩
  exact (((stable_ratios hd J h β κ hJ hβ hk hs).2.eventually (gt_mem_nhds hr)).mono
    fun _ h => h.le).frequently

theorem failure_forces_lower (hs : ¬ StableForAllBudgets d J h β κ) :
    ∀ᶠ b in atTop, r < timeRatio (gibbsHalfTime d J h β κ) b ∧
      r < timeRatio (classicalQuarterTime d J h β) b := by
  have hq := not_frequently.mp (mt (sparse_quantum_iff hd J h β κ hJ hβ hk H hH r hr hm).mp hs)
  have hc := not_frequently.mp (mt (sparse_classical_iff hd J h β κ hJ hβ hk H hH r hr hm).mp hs)
  filter_upwards [hq,hc] with b hb hb'
  exact ⟨lt_of_not_ge hb,lt_of_not_ge hb'⟩

theorem mixing_time_dichotomy :
    (StableForAllBudgets d J h β κ ∧
      HasLogTime d (gibbsHalfTime d J h β κ) ∧ HasLogTime d (classicalQuarterTime d J h β) ∧
      Tendsto (timeRatio (gibbsHalfTime d J h β κ)) atTop (𝓝 0) ∧
      Tendsto (timeRatio (classicalQuarterTime d J h β)) atTop (𝓝 0)) ∨
    (¬ StableForAllBudgets d J h β κ ∧
      ∀ᶠ b in atTop, r < timeRatio (gibbsHalfTime d J h β κ) b ∧
        r < timeRatio (classicalQuarterTime d J h β) b) := by
  by_cases hs : StableForAllBudgets d J h β κ
  · exact .inl ⟨hs,(log_mixing_iff_stable hd J h β κ hJ hβ hk).mpr hs,
      (classical_log_iff_stable hd J h β κ hJ hβ hk).mpr hs,
      stable_ratios hd J h β κ hJ hβ hk hs⟩
  · exact .inr ⟨hs,failure_forces_lower hd J h β κ hJ hβ hk H hH r hr hm hs⟩

end
end IsingStability.Stopped
