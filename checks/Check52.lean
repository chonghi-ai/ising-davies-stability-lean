import TimeDichotomy

open IsingStability.Stopped Filter Topology
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

#print IsingStability.Stopped.heatDiag
#print IsingStability.Stopped.classicalKernel
#print IsingStability.Stopped.classicalTV
#print IsingStability.Stopped.classicalTime
#print IsingStability.Stopped.classicalWorstTV
#print IsingStability.Stopped.classicalQuarterTime
#print IsingStability.Stopped.gibbsHalfTime
#print IsingStability.Stopped.gibbsDistance
#print IsingStability.Stopped.polyTime
#print IsingStability.Stopped.HeatDecay
#print IsingStability.Stopped.comparisonGap
#print IsingStability.Stopped.shortSlope
#print IsingStability.Stopped.comparisonMajorant
#print IsingStability.Stopped.TestWitness
#print IsingStability.Stopped.SizeEstimate
#print IsingStability.Stopped.UniformStability
#print IsingStability.Stopped.StableForAllBudgets
#print IsingStability.Stopped.HasLogTime
#print IsingStability.Stopped.HasPolyTime
#print IsingStability.Stopped.GoodSides
#print IsingStability.Stopped.timeRatio
#print IsingStability.Stopped.gapConstant
#check IsingStability.Stopped.heatDiag_evolve
#check IsingStability.Stopped.torus_heatQ_apply
#check IsingStability.Stopped.reference_diagonal_gen
#check IsingStability.Stopped.reference_diagonal_flow
#check IsingStability.Stopped.classical_kernel_test
#check IsingStability.Stopped.classical_kernel_add
#check IsingStability.Stopped.classical_error
#check IsingStability.Stopped.classical_tv_test
#check IsingStability.Stopped.classical_tv_attains
#check IsingStability.Stopped.classical_kernel_continuous
#check IsingStability.Stopped.classical_tv_continuous
#check IsingStability.Stopped.classical_time_closed
#check IsingStability.Stopped.heat_diag_norm
#check IsingStability.Stopped.heat_point_state
#check IsingStability.Stopped.heat_gibbs_trace
#check IsingStability.Stopped.heat_test_bound
#check IsingStability.Stopped.heat_gap_le_distance
#check IsingStability.Stopped.uTorus_le_distance
#check IsingStability.Stopped.heat_diag_single
#check IsingStability.Stopped.classical_kernel_eq
#check IsingStability.Stopped.classical_kernel_nonneg
#check IsingStability.Stopped.classical_kernel_sum
#check IsingStability.Stopped.classical_gibbs_at
#check IsingStability.Stopped.classical_tv_le_distance
#check IsingStability.Stopped.classical_time_attained
#check IsingStability.Stopped.classical_tv_weighted
#check IsingStability.Stopped.classical_tv_mono
#check IsingStability.Stopped.classical_tv_product
#check IsingStability.Stopped.uTorus_le_twice_tv
#check IsingStability.Stopped.classical_time_pos
#check IsingStability.Stopped.classical_tv_floor
#check IsingStability.Stopped.classical_time_decay
#check IsingStability.Stopped.comparison_log_pos
#check IsingStability.Stopped.polyTime_pos
#check IsingStability.Stopped.comparison_log_le
#check IsingStability.Stopped.polyTime_slow
#check IsingStability.Stopped.linear_box_bound
#check IsingStability.Stopped.margin_eventually_le
#check IsingStability.Stopped.scale_margin
#check IsingStability.Stopped.slow_eventually_le
#check IsingStability.Stopped.scaled_exp_box_le
#check IsingStability.Stopped.scaled_exp_box_decay
#check IsingStability.Stopped.exp_box_decay
#check IsingStability.Stopped.floor_box_decay_of_margin
#check IsingStability.Stopped.floor_box_decay
#check IsingStability.Stopped.floor_box_sandwich
#check IsingStability.Stopped.floor_box_decay_iff
#check IsingStability.Stopped.gap_eventually_le
#check IsingStability.Stopped.endpoint_box_lower
#check IsingStability.Stopped.endpoint_box_not_decay
#check IsingStability.Stopped.frequent_side_scale
#check IsingStability.Stopped.gibbs_half_pos
#check IsingStability.Stopped.quantum_heat_decay
#check IsingStability.Stopped.upgrade_sandwich
#check IsingStability.Stopped.upgrade_limits
#check IsingStability.Stopped.equation_56
#check IsingStability.Stopped.classical_time_le_quantum
#check IsingStability.Stopped.classical_time_le_gibbs
#check IsingStability.Stopped.short_slope_ge
#check IsingStability.Stopped.comparison_majorant_zero
#check IsingStability.Stopped.comparison_majorant_mono
#check IsingStability.Stopped.eventual_v2_test
#check IsingStability.Stopped.witness_criterion
#check IsingStability.Stopped.stability_of_witness
#check IsingStability.Stopped.exponential_stop
#check IsingStability.Stopped.exp_mixing_time_bound
#check IsingStability.Stopped.perturbed_mixing_time
#check IsingStability.Stopped.empty_family_mixing
#check IsingStability.Stopped.log_time_scale
#check IsingStability.Stopped.log_time_of_stability
#check IsingStability.Stopped.classical_heat_decay
#check IsingStability.Stopped.upgrade_v2_witness
#check IsingStability.Stopped.stability_of_polylog_mixing
#check IsingStability.Stopped.stability_from_one_budget
#check IsingStability.Stopped.polylog_mixing_iff_stable
#check IsingStability.Stopped.log_mixing_iff_stable
#check IsingStability.Stopped.classical_worst_bound
#check IsingStability.Stopped.uTorus_le_classical
#check IsingStability.Stopped.classical_worst_le_gibbs
#check IsingStability.Stopped.classical_equation_56
#check IsingStability.Stopped.classical_upgrade_witness
#check IsingStability.Stopped.stability_of_classical_polylog
#check IsingStability.Stopped.classical_log_iff_stable
#check IsingStability.Stopped.classical_polylog_iff_stable
#check IsingStability.Stopped.comparison_time_budget
#check IsingStability.Stopped.good_sides_of_frequent
#check IsingStability.Stopped.witness_on_good_sides
#check IsingStability.Stopped.witness_of_gap
#check IsingStability.Stopped.witness_of_slow_sequence
#check IsingStability.Stopped.witness_of_frequent_sides
#check IsingStability.Stopped.poly_time_ratio
#check IsingStability.Stopped.log_time_ratio
#check IsingStability.Stopped.sparse_time_upgrade
#check IsingStability.Stopped.upgrade_on_subsequence
#check IsingStability.Stopped.stable_ratios
#check IsingStability.Stopped.sparse_quantum_iff
#check IsingStability.Stopped.sparse_classical_iff
#check IsingStability.Stopped.failure_forces_lower
#check IsingStability.Stopped.mixing_time_dichotomy
#check IsingStability.Stopped.gap_constant_valid
#check IsingStability.Stopped.lower_time_iff
#check IsingStability.Stopped.dimension_only_alternative
#check IsingStability.Stopped.one_subsequence_iff

section Comparison

example (J h β κ t : ℝ) (f : Spin (TorusSite 1 3) → ℝ) :
    EntryFlow.flow (observableDual (referenceGen 1 3 J h β κ)) t (heatDiag f) =
      heatDiag (evolveAt (heatQ (torusProb J h β)) t f) :=
  reference_diagonal_flow J h β κ t f

example (d b : ℕ) (hb : 3 ≤ b) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t) :
    uTorus d b hb J h β t ≤ 2 * classicalWorstTV d b J h β t ∧
    2 * classicalWorstTV d b J h β t ≤ gibbsDistance d b J h β κ t :=
  ⟨uTorus_le_classical d b hb J h β t, classical_worst_le_gibbs d b hb J h β κ t hk ht⟩

example (d b : ℕ) (hb : 3 ≤ b) :
    1 ≤ gibbsDistance d b 1 0 0 0 0 := by
  simpa only [uTorus_zero,gibbsDistance] using uTorus_le_distance d b hb 1 0 0 0 0 le_rfl le_rfl

example (d b : ℕ) (hb : 3 ≤ b) :
    0 < classicalQuarterTime d 1 0 0 b ∧
    classicalQuarterTime d 1 0 0 b ≤ gibbsHalfTime d 1 0 0 0 b :=
  ⟨classical_time_pos d b hb 1 0 0 zero_le_one le_rfl,
    classical_time_le_gibbs d b hb 1 0 0 0 zero_le_one le_rfl le_rfl⟩

example (d b : ℕ) (hb : 3 ≤ b) (T : ℝ) (hT : 0 < T)
    (ht : gibbsHalfTime d 1 0 0 0 b ≤ T) :
    uTorus d b hb 1 0 0 T ≤ 1/2 := by
  have h := (quantum_heat_decay d 1 0 0 0 zero_le_one le_rfl le_rfl).bound b hb T hT ht T le_rfl
  simpa [div_self hT.ne'] using h

example (d b : ℕ) (hb : 3 ≤ b) (T : ℝ) (hT : 0 < T)
    (ht : classicalQuarterTime d 1 0 0 b ≤ T) :
    uTorus d b hb 1 0 0 T ≤ 1/2 := by
  have h := (classical_heat_decay d 1 0 0 zero_le_one le_rfl).bound b hb T hT ht T le_rfl
  simpa [div_self hT.ne'] using h

end Comparison

section Asymptotics

example (d s : ℕ) :
    Tendsto (fun n : ℕ => polyTime d (2*s*n+3) 1 (3/2) * Real.log (n:ℝ) / (n:ℝ))
      atTop (𝓝 0) := polyTime_slow d s 1 (3/2) zero_lt_one (by norm_num)

example : ¬ Tendsto (fun n : ℕ => boxVol 2 (3*n) * (1/2:ℝ)^⌊(n:ℝ)/endpointTime 2 n⌋₊)
    atTop (𝓝 0) := endpoint_box_not_decay 2 3 (by decide) (by decide)

example (d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    1 ≤ boxVol d (s*2) * (1/2:ℝ)^⌊(2:ℝ)/endpointTime d 2⌋₊ := by
  simpa only [Nat.cast_ofNat] using (endpoint_box_lower d s 2 hd hs le_rfl).2.2

example (d s : ℕ) (hd : 0 < d) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (h : ∀ᶠ n : ℕ in atTop, u n * Real.log (n:ℝ) / (n:ℝ) ≤ Real.log 2 / (2*d)) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine floor_box_decay_of_margin d s u hp _ (by positivity) ?_ h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos (by positivity : 0 < (d:ℝ)) hl]

example (d : ℕ) (hd : 0 < d) : 0 < gapConstant d := (gap_constant_valid hd).1

end Asymptotics

section Upgrade
variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
include hd hJ hβ hk

example (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) (H : ℝ) (hH : 0 < H) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      AllPerturbations d L J h β κ ε H (8 * ((L^d : ℕ) : ℝ)) c :=
  stability_of_polylog_mixing hd J h β κ hJ hβ hk a q ha hq hb H hH

example (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → classicalTime d b J h β (1/4) ≤ polyTime d b a q) :
    StableForAllBudgets d J h β κ :=
  stability_of_classical_polylog hd J h β κ hJ hβ hk a q ha hq hb

example : HasPolyTime d (gibbsHalfTime d J h β κ) ↔
    HasLogTime d (classicalQuarterTime d J h β) :=
  (polylog_mixing_iff_stable hd J h β κ hJ hβ hk).trans
    (classical_log_iff_stable hd J h β κ hJ hβ hk).symm

example : HasPolyTime d (classicalQuarterTime d J h β) ↔
    HasLogTime d (gibbsHalfTime d J h β κ) :=
  (classical_polylog_iff_stable hd J h β κ hJ hβ hk).trans
    (log_mixing_iff_stable hd J h β κ hJ hβ hk).symm

example (H : ℝ) (hH : 0 < H) (hs : UniformStability d J h β κ H) :
    StableForAllBudgets d J h β κ :=
  stability_from_one_budget hd J h β κ hJ hβ hk H hH hs

example (hf : ∃ᶠ b in atTop, timeRatio (gibbsHalfTime d J h β κ) b ≤ gapConstant d) :
    StableForAllBudgets d J h β κ :=
  (sparse_quantum_iff hd J h β κ hJ hβ hk 1 zero_lt_one _ (gap_constant_valid hd).1
    (gap_constant_valid hd).2).mp hf

example (hs : ∀ B : ℕ, ∃ b : ℕ, B ≤ b ∧ 3 ≤ b ∧
    classicalQuarterTime d J h β b ≤ gapConstant d * b / Real.log b) :
    StableForAllBudgets d J h β κ :=
  (one_subsequence_iff hd J h β κ hJ hβ hk).mp hs

example (hn : ¬ StableForAllBudgets d J h β κ) :
    ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      gapConstant d * b / Real.log b < classicalQuarterTime d J h β b ∧
      classicalQuarterTime d J h β b ≤ gibbsHalfTime d J h β κ b := by
  rcases dimension_only_alternative hd J h β κ hJ hβ hk with hh | hh
  · exact (hn hh.1).elim
  · exact hh.2

end Upgrade
