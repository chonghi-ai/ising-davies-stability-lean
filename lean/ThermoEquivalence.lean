import ThermoUniform
import ThermoConverse
import ThermoSparse

/-!
# Equivalent tests for the thermodynamic gap

The endpoint criterion is independent of the quantum parameter when
the auxiliary budget is fixed at one. A failure gives a lower bound
at every sufficiently large integer time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem gap_power_decay {f : ℝ → ℝ} (hf : GapRelaxation f)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * f n) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,he⟩ := hf
  have hlim := (exp_box_decay k 1 c hc).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => mul_nonneg (by positivity) (hpos n (Nat.cast_nonneg n)))
    (fun n => ?_) hlim
  have hn : (n:ℝ)^k ≤ boxVol k (1*n) := by
    unfold boxVol
    exact_mod_cast Nat.pow_le_pow_left (show n ≤ 2*(1*n)+1 by omega) k
  rw [mul_left_comm C]
  exact mul_le_mul hn (he n (Nat.cast_nonneg n)) (hpos n (Nat.cast_nonneg n)) (boxVol_pos _ _).le

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : PairComparison d J h β)

include hd hJ hβ hk hp

theorem endpoint_decay_of_stability (H : ℝ) (hs : StableForAllBudgets d J h β κ) :
    ∀ᶠ n : ℕ in atTop,
      4*(2*(shortSlope d H:ℝ))^d * (n:ℝ)^d * uInfinity d J h β n ≤ 1 := by
  have hl := (limit_relaxation_iff_stable hd J h β κ hk hp hJ hβ).mpr hs
  have ht := (gap_power_decay hl (fun t ht => (uInfinity_mem hp hJ hβ t ht).1) d).const_mul
    (4*(2*(shortSlope d H:ℝ))^d)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [mul_assoc]
  exact hn.le

theorem endpoint_relaxation_iff_stable (H : ℝ) (hH : 0 < H) :
    (∃ᶠ n : ℕ in atTop,
      4*(2*(shortSlope d H:ℝ))^d * (n:ℝ)^d * uInfinity d J h β n ≤ 1) ↔
    StableForAllBudgets d J h β κ :=
  ⟨stability_of_endpoint_relaxation hd J h β κ hJ hβ hk hp H hH,
    fun hs => (endpoint_decay_of_stability hd J h β κ hJ hβ hk hp H hs).frequently⟩

theorem sparse_relaxation_iff_stable (H : ℝ) (hH : 0 < H)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    (∃ᶠ n : ℕ in atTop,
      4*(2*(shortSlope d H:ℝ)*n-3+a)^d * uInfinity d J h β n ≤ 1) ↔
    StableForAllBudgets d J h β κ := by
  refine ⟨stability_of_sparse_relaxation hd J h β κ hJ hβ hk hp H hH a ha ha',?_⟩
  intro hs
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℕ),
    endpoint_decay_of_stability hd J h β κ hJ hβ hk hp H hs] with n hn ht
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsl : 4 ≤ (shortSlope d H:ℝ) := by exact_mod_cast short_slope_ge d H hH.le
  have hprod := mul_le_mul hsl hn' (by norm_num) (by positivity)
  have h₁ : 0 ≤ 2*(shortSlope d H:ℝ)*n-3+a := by linarith only [hprod,ha]
  have h₂ : 2*(shortSlope d H:ℝ)*n-3+a ≤ 2*(shortSlope d H:ℝ)*n := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ d) (by norm_num : (0:ℝ) ≤ 4))
    (uInfinity_mem hp hJ hβ n (Nat.cast_nonneg n)).1) ?_
  rw [mul_pow (2*(shortSlope d H:ℝ)), ← mul_assoc]
  exact ht

theorem power_decay_iff_stable :
    Tendsto (fun n : ℕ => (n:ℝ)^d * uInfinity d J h β n) atTop (𝓝 0) ↔
      StableForAllBudgets d J h β κ := by
  constructor
  · intro hlim
    have ht := hlim.const_mul (4*(2*(shortSlope d 1:ℝ))^d)
    rw [mul_zero] at ht
    apply stability_of_endpoint_relaxation hd J h β κ hJ hβ hk hp 1 zero_lt_one
    apply Eventually.frequently
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [mul_assoc]
    exact hn.le
  · intro hs
    have hl := (limit_relaxation_iff_stable hd J h β κ hk hp hJ hβ).mpr hs
    exact gap_power_decay hl (fun t ht => (uInfinity_mem hp hJ hβ t ht).1) d

omit hk in
theorem sparse_time_iff_exponential :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      4*(2*(shortSlope d 1:ℝ))^d * (n:ℝ)^d * uInfinity d J h β n ≤ 1) ↔
    GapRelaxation (uInfinity d J h β) := by
  rw [← frequently_atTop, endpoint_relaxation_iff_stable hd J h β 0 hJ hβ le_rfl hp 1 zero_lt_one,
    limit_relaxation_iff_stable hd J h β 0 le_rfl hp hJ hβ]

omit hk in
theorem relaxation_alternative :
    GapRelaxation (uInfinity d J h β) ∨
    (¬ GapRelaxation (uInfinity d J h β) ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 < 4*(2*(shortSlope d 1:ℝ)*n-2)^d * uInfinity d J h β n) := by
  by_cases hh : GapRelaxation (uInfinity d J h β)
  · exact .inl hh
  have hs := mt (limit_relaxation_iff_stable hd J h β 0 le_rfl hp hJ hβ).mpr hh
  have ht := eventual_limit_obstruction hd J h β 0 hJ hβ le_rfl hp 1 zero_lt_one
    1 zero_lt_one le_rfl hs
  refine .inr ⟨hh,eventually_atTop.mp ?_⟩
  filter_upwards [ht] with n hn
  rw [show 2*(shortSlope d 1:ℝ)*n-2 = 2*(shortSlope d 1:ℝ)*n-3+1 by ring]
  exact hn

end
end IsingStability.Stopped
