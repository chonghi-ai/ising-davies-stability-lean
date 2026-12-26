import ComparisonTest
import LogConverse
import ClassicalTV

/-!
# Theorem 5.2

An upper bound on mixing times of the unperturbed full tori suffices.
For each fixed weighted budget the conclusion is simultaneous in the
target size, the amplitude and the entire perturbation family.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def StableForAllBudgets (d : ℕ) (J h β κ : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → UniformStability d J h β κ H

def HasPolyTime (d : ℕ) (τ : ℕ → ℝ) : Prop :=
  ∃ a q : ℝ, 0 < a ∧ 0 < q ∧ ∀ b, 3 ≤ b → τ b ≤ polyTime d b a q

def HasLogTime (d : ℕ) (τ : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ b, 3 ≤ b → τ b ≤ polyTime d b a 1

def classicalQuarterTime (d : ℕ) (J h β : ℝ) (b : ℕ) : ℝ :=
  classicalTime d b J h β (1/4)

theorem classical_heat_decay (d : ℕ) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    HeatDecay d J h β (classicalQuarterTime d J h β) where
  positive b hb := classical_time_pos d b hb J h β hJ hβ
  bound _ hb := classical_time_decay hb J h β hJ hβ

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hd hJ hβ hk

/-- The v2 proof with exactly the original slope, test and threshold. -/
theorem upgrade_v2_witness (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q)
    (H : ℝ) (hH : 0 < H) :
    let s := originalSlope d κ H
    ∃ n : ℕ, 1 ≤ n ∧ comparisonMajorant d s (dephasingRate d J h β κ) n
      (comparisonGap d s J h β n) ≤ 1/4 ∧
      CriterionConclusion d (s*n) J h β κ H n (originalThreshold d (s*n) κ H n) := by
  intro s
  have hev := eventual_v2_test d J h β κ H hJ hβ hk a q ha hq hb
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and hev).exists
  have hl : 2*(s*n)+3 ≤ 2*s*n+3 := by rw [mul_assoc]
  exact ⟨n,hn,ht,finite_size_criterion_nat hd (s*n) hl J h β κ hJ hβ hk H hH n hn rfl ht⟩

theorem stability_of_polylog_mixing (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) :
    StableForAllBudgets d J h β κ := by
  intro H hH
  obtain ⟨_,_,_,hc⟩ := upgrade_v2_witness hd J h β κ hJ hβ hk a q ha hq hb H hH
  exact hc.uniform

/-- The empty perturbation at one budget already yields a logarithmic
bound on the reference flow. This makes the upgrade independent of
the budget used to certify unperturbed mixing. -/
theorem stability_from_one_budget (H : ℝ) (hH : 0 < H)
    (hs : UniformStability d J h β κ H) : StableForAllBudgets d J h β κ := by
  obtain ⟨a,ha,hb⟩ := log_time_of_stability J h β κ H hk hH hs
  exact stability_of_polylog_mixing hd J h β κ hJ hβ hk a 1 ha zero_lt_one hb

theorem polylog_mixing_iff_stable :
    HasPolyTime d (gibbsHalfTime d J h β κ) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨a,q,ha,hq,hb⟩
    exact stability_of_polylog_mixing hd J h β κ hJ hβ hk a q ha hq hb
  · intro hs
    obtain ⟨a,ha,hb⟩ := log_time_of_stability J h β κ 1 hk zero_lt_one (hs 1 zero_lt_one)
    exact ⟨a,1,ha,zero_lt_one,hb⟩

theorem log_mixing_iff_stable :
    HasLogTime d (gibbsHalfTime d J h β κ) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨a,ha,hb⟩
    exact stability_of_polylog_mixing hd J h β κ hJ hβ hk a 1 ha zero_lt_one hb
  · intro hs
    exact log_time_of_stability J h β κ 1 hk zero_lt_one (hs 1 zero_lt_one)

end
end IsingStability.Stopped
