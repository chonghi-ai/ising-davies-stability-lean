import ThermoIdentification
import Theorem52

/-!
# Corollary 6.2 from the thermodynamic relaxation estimate

First select an integer time that passes a strict test for the limiting
function. Only then select the comparison torus. This argument uses
the original slope, radius and threshold of Theorem 5.1.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem limit_exponential_test (d s : ℕ) (α : ℝ) (ha : 0 < α) (f : ℝ → ℝ)
    (C c : ℝ) (hc : 0 < c) (he : ∀ t : ℝ, 0 ≤ t → f t ≤ C * Real.exp (-c*t)) :
    ∀ᶠ n : ℕ in atTop, comparisonMajorant d s α n (f n) < 1/4 := by
  have hlim : Tendsto (fun n : ℕ => boxVol d (s*n) * (C * Real.exp (-c*n))) atTop (𝓝 0) := by
    simpa only [mul_left_comm C, mul_zero] using (exp_box_decay d s c hc).const_mul C
  have hl := comparison_majorant_zero d s α ha (fun n => C * Real.exp (-c*n)) hlim
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn
  exact (comparison_majorant_mono d s α n (he n (Nat.cast_nonneg n))).trans_lt hn

theorem finite_test_of_limit {d : ℕ} {J h β : ℝ} (hp : PairComparison d J h β)
    (s : ℕ) (α : ℝ) (n : ℕ)
    (ht : comparisonMajorant d s α n (uInfinity d J h β n) < 1/4) :
    ∀ᶠ b : ℕ in atTop, 2*s*n+3 ≤ b ∧
      comparisonMajorant d s α n (sideGap d J h β n b) < 1/4 := by
  have hlim : Tendsto (fun b => comparisonMajorant d s α n (sideGap d J h β n b))
      atTop (𝓝 (comparisonMajorant d s α n (uInfinity d J h β n))) := by
    unfold comparisonMajorant
    exact (((sideGap_tendsto hp n (Nat.cast_nonneg n)).add_const _).add_const _).const_mul _
  exact (eventually_ge_atTop (2*s*n+3)).and (hlim.eventually (gt_mem_nhds ht))

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : PairComparison d J h β)

include hd hJ hβ hk hp

theorem relaxation_v2_witness (C c : ℝ) (hc : 0 < c)
    (he : ∀ t : ℝ, 0 ≤ t → uInfinity d J h β t ≤ C * Real.exp (-c*t))
    (H : ℝ) (hH : 0 < H) :
    let s := originalSlope d κ H
    ∃ n : ℕ, 1 ≤ n ∧ ∃ b : ℕ, ∃ hb : 2*s*n+3 ≤ b,
      comparisonMajorant d s (dephasingRate d J h β κ) n
        (uTorus d b (by omega) J h β n) < 1/4 ∧
      CriterionConclusion d (s*n) J h β κ H n (originalThreshold d (s*n) κ H n) := by
  intro s
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (limit_exponential_test d s _ (dephasingRate_pos d J h β κ hk) _ C c hc he)).exists
  obtain ⟨b,hb,hb'⟩ := (finite_test_of_limit hp s _ n ht).exists
  rw [sideGap_eq _ _ _ _ _ b (by omega)] at hb'
  have hl : 2*(s*n)+3 ≤ b := by rw [← mul_assoc]; exact hb
  exact ⟨n,hn,b,hb,hb',finite_size_criterion_nat hd _ hl J h β κ hJ hβ hk H hH n hn rfl hb'.le⟩

theorem stability_of_limit_relaxation (C c : ℝ) (_hC : 0 < C) (hc : 0 < c)
    (he : ∀ t : ℝ, 0 ≤ t → uInfinity d J h β t ≤ C * Real.exp (-c*t)) :
    StableForAllBudgets d J h β κ := by
  intro H hH
  obtain ⟨_,_,_,_,_,hr⟩ := relaxation_v2_witness hd J h β κ hJ hβ hk hp C c hc he H hH
  exact hr.uniform

theorem stability_of_graphical_relaxation (g : ℝ → ℝ) (hg : GraphicalCouplings d J h β g)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (he : ∀ t : ℝ, 0 ≤ t → g t ≤ C * Real.exp (-c*t)) :
    StableForAllBudgets d J h β κ := by
  apply stability_of_limit_relaxation hd J h β κ hJ hβ hk hp C c hC hc
  intro t ht
  rw [uInfinity_identification hp hg t ht]
  exact he t ht

end
end IsingStability.Stopped
