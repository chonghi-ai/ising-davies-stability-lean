import ThermoCore
import ThermoUpgrade

/-!
# Relaxation along a sparse set of integer times

The reduced maximum test works with a prescribed comparison side.
One fixed auxiliary budget suffices to conclude stability at all budgets.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem thermo_diagonal_error {d : ℕ} {J h β : ℝ}
    (hp : PairComparison d J h β) (H : ℝ) (hH : 0 ≤ H)
    (n : ℕ) (hn : 1 ≤ n) :
    let s := shortSlope d H
    |comparisonGap d s J h β n - uInfinity d J h β n| ≤ Real.exp (-(n:ℝ)) := by
  intro s
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hR : 4 ≤ s*n :=
    (short_slope_ge d H hH).trans (Nat.le_mul_of_pos_right s hn)
  have hshort :
      (2*(d:ℝ)*Real.exp 2 + reducedRate d H + 4)*(n:ℝ) ≤ ((s*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hb : 2*(s*n)+3 ≤ 2*s*n+3 := by rw [mul_assoc]
  refine (uInfinity_theta hp n (Nat.cast_nonneg n) (s*n) (by omega) _ hb).trans ?_
  have hh : halfLayer (s*n) ≤ s*n := by unfold halfLayer; omega
  refine (speedTheta_antitone d n (Nat.cast_nonneg n) hh).trans
    ((speedTheta_half_short d _ _ _ ht hshort).trans ?_)
  apply Real.exp_le_exp.mpr
  linarith only [ht, mul_nonneg (reducedRate_nonneg d H hH) (Nat.cast_nonneg (α := ℝ) n)]

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : PairComparison d J h β) (H : ℝ) (hH : 0 < H)

include hd hJ hβ hk hp hH

theorem thermo_sparse_witness (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hf : ∃ᶠ n : ℕ in atTop,
      4*(2*(shortSlope d H:ℝ)*n-3+a)^d * uInfinity d J h β n ≤ 1) :
    let s := shortSlope d H
    ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧
      CriterionConclusion d (s*n) J h β κ H n (reducedThreshold d (s*n) J h β κ H n) := by
  intro s
  have herr := thermo_errors d s a _ ha (dephasingRate_pos d J h β κ hk)
  apply (hf.and_eventually ((eventually_ge_atTop (1:ℕ)).and herr)).mono
  rintro n ⟨hs,hn,he,hz⟩
  have hR : 4 ≤ s*n :=
    (short_slope_ge d H hH.le).trans (Nat.le_mul_of_pos_right s hn)
  have hshort :
      (2*(d:ℝ)*Real.exp 2 + reducedRate d H + 4)*(n:ℝ) ≤ ((s*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hb : 2*(s*n)+3 ≤ 2*s*n+3 := by rw [mul_assoc]
  refine ⟨hn,finite_size_criterion_max hd _ hb J h β κ hJ hβ hk n (by exact_mod_cast hn)
    H hH hR hshort ?_⟩
  apply thermo_max_test hd hR a (uInfinity d J h β n) _ _ _ ha ha'
    (uInfinity_mem hp hJ hβ n (Nat.cast_nonneg n)).1 _ _ he hz
  · have h := (abs_le.mp (thermo_diagonal_error hp H hH.le n hn)).2
    exact (sub_le_iff_le_add'.mp h)
  · rw [Nat.cast_mul, ← mul_assoc]
    exact hs

theorem stability_of_sparse_relaxation (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hf : ∃ᶠ n : ℕ in atTop,
      4*(2*(shortSlope d H:ℝ)*n-3+a)^d * uInfinity d J h β n ≤ 1) :
    StableForAllBudgets d J h β κ := by
  obtain ⟨_,_,hproof⟩ := (thermo_sparse_witness hd J h β κ hJ hβ hk hp H hH a ha ha' hf).exists
  exact stability_from_one_budget hd J h β κ hJ hβ hk H hH hproof.uniform

/-- A dimension-only coefficient, with the endpoint included. -/
theorem stability_of_endpoint_relaxation
    (hf : ∃ᶠ n : ℕ in atTop,
      4*(2*(shortSlope d H:ℝ))^d * (n:ℝ)^d * uInfinity d J h β n ≤ 1) :
    StableForAllBudgets d J h β κ := by
  apply stability_of_sparse_relaxation hd J h β κ hJ hβ hk hp H hH 1 zero_lt_one le_rfl
  apply (hf.and_eventually (eventually_ge_atTop (1:ℕ))).mono
  rintro n ⟨hs,hn⟩
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsl : 4 ≤ (shortSlope d H : ℝ) := by exact_mod_cast short_slope_ge d H hH.le
  have hprod := mul_le_mul hsl ht (by norm_num) (by positivity)
  have h₁ : 0 ≤ 2*(shortSlope d H:ℝ)*n-3+1 := by linarith only [hprod]
  have h₂ : 2*(shortSlope d H:ℝ)*n-3+1 ≤ 2*(shortSlope d H:ℝ)*n := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ d) (by norm_num : (0:ℝ) ≤ 4))
    (uInfinity_mem hp hJ hβ n (Nat.cast_nonneg n)).1) ?_
  rw [mul_pow (2*(shortSlope d H:ℝ)), ← mul_assoc]
  exact hs

theorem eventual_limit_obstruction (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : ¬ StableForAllBudgets d J h β κ) :
    ∀ᶠ n : ℕ in atTop,
      1 < 4*(2*(shortSlope d H:ℝ)*n-3+a)^d * uInfinity d J h β n := by
  by_contra hfail
  apply hs
  apply stability_of_sparse_relaxation hd J h β κ hJ hβ hk hp H hH a ha ha'
  exact (show ∃ᶠ n : ℕ in atTop,
    ¬ 1 < 4*(2*(shortSlope d H:ℝ)*n-3+a)^d * uInfinity d J h β n from
      not_eventually.mp hfail).mono fun _ hn => le_of_not_gt hn

end
end IsingStability.Stopped
