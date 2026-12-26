import DoubledGap
import TorusLimit

/-!
# A liminf criterion with a strict gap on failure

The condition is written in order form, so that sequences escaping to
positive infinity cannot be mistaken for a finite lower limit. A smaller
auxiliary budget raises the threshold by a strictly positive amount.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def sparseTimeCutoff (d : ℕ) (H : ℝ) : ℝ := 1 / (4 * (2 * (shortSlope d H : ℝ)) ^ d)

theorem sparse_time_factor_pos (d : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    0 < 4 * (2 * (shortSlope d H : ℝ)) ^ d := by
  have hs : 0 < shortSlope d H := lt_of_lt_of_le (by decide : 0 < 4) (short_slope_ge d H hH)
  positivity

theorem cutoff_lt_half_budget {d : ℕ} (hd : 0 < d) :
    sparseTimeCutoff d 1 < sparseTimeCutoff d (1/2) := by
  apply one_div_lt_one_div_of_lt (sparse_time_factor_pos d (1/2) (by norm_num))
  have hs : (shortSlope d (1/2) : ℝ) < shortSlope d 1 := by
    rw [half_budget_slope, Nat.cast_add, Nat.cast_one]
    linarith
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hs (by norm_num : (0:ℝ) < 2))
      (by positivity) hd.ne') (by norm_num)

theorem sparse_time_cutoffs_two :
    sparseTimeCutoff 2 1 = 1/118336 ∧ sparseTimeCutoff 2 (1/2) = 1/115600 := by
  have hp : shortSlope 2 (1/2) = 85 := by
    have hs := half_budget_slope 2
    rw [short_slope_two] at hs
    omega
  norm_num [sparseTimeCutoff,short_slope_two,hp]

/-- The extended lower limit of the scaled gap at integer times is
at most z. This admits a sequence approaching z strictly from above. -/
def scaledGapLiminfLE (d : ℕ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ y : ℝ, z < y → ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ d * f n ≤ y

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd hJ hβ

theorem sparse_cutoff_iff_relaxation (H : ℝ) (hH : 0 < H) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) ^ d * uInfinity d J h β n ≤ sparseTimeCutoff d H) ↔
      GapRelaxation (uInfinity d J h β) := by
  rw [torus_relaxation_iff_stability hd J h β hJ hβ 0 le_rfl,
    ← endpoint_relaxation_iff_stable hd J h β 0 hJ hβ le_rfl
      (torus_pair_comparison hd J h β hJ hβ) H hH]
  simp only [sparseTimeCutoff, le_div_iff₀' (sparse_time_factor_pos d H hH.le), mul_assoc]

theorem sparse_liminf_iff_relaxation :
    scaledGapLiminfLE d (uInfinity d J h β) (sparseTimeCutoff d 1) ↔
      GapRelaxation (uInfinity d J h β) := by
  constructor
  · intro hlim
    exact (sparse_cutoff_iff_relaxation hd J h β hJ hβ (1/2) (by norm_num)).mp
      (hlim _ (cutoff_lt_half_budget hd))
  · intro he z hz
    have hp : 0 < sparseTimeCutoff d 1 := one_div_pos.mpr (sparse_time_factor_pos d 1 zero_le_one)
    have ht := gap_power_decay he (fun t ht =>
      (uInfinity_mem (torus_pair_comparison hd J h β hJ hβ) hJ hβ t ht).1) d
    exact (ht.eventually (gt_mem_nhds (hp.trans hz))).frequently.mono (fun _ hn => hn.le)

theorem sparse_liminf_iff_stability (κ : ℝ) (hk : 0 ≤ κ) :
    scaledGapLiminfLE d (uInfinity d J h β) (sparseTimeCutoff d 1) ↔
      StableForAllBudgets d J h β κ :=
  (sparse_liminf_iff_relaxation hd J h β hJ hβ).trans
    (torus_relaxation_iff_stability hd J h β hJ hβ κ hk)

theorem sparse_liminf_obstruction (hf : ¬ GapRelaxation (uInfinity d J h β)) :
    sparseTimeCutoff d 1 < sparseTimeCutoff d (1/2) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        sparseTimeCutoff d (1/2) < (n : ℝ) ^ d * uInfinity d J h β n := by
  have hn := mt (sparse_cutoff_iff_relaxation hd J h β hJ hβ (1/2) (by norm_num)).mp hf
  exact ⟨cutoff_lt_half_budget hd, eventually_atTop.mp
    ((not_frequently.mp hn).mono fun _ hbad => lt_of_not_ge hbad)⟩

end
end IsingStability.Stopped

