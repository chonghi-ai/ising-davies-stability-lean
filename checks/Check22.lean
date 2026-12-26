import TorusTime
import DephasingExample

open IsingStability.Stopped Filter Topology
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

#print IsState
#print StationaryState
#print StateSemigroup
#print StateProjection
#print replacement
#print traceTests
#print traceNorm
#print mixingValues
#print mixingDistance
#print SuccessiveMixing
#print mixingTime
#print referenceGen
#print torusGibbs
#print ExponentialMixing
#print AllPerturbations
#print SizeEstimate
#print UniformStability
#print CriterionConclusion
#print originalThreshold
#print reducedThreshold
#check IsingStability.Stopped.torus_diagonal_generator
#check IsingStability.Stopped.diagonal_maximum
#check IsingStability.Stopped.diagonal_strict
#check IsingStability.Stopped.step_remainder
#check IsingStability.Stopped.half_pow_exp
#check IsingStability.Stopped.half_pow_floor_lt
#check IsingStability.Stopped.half_pow_floor
#check IsingStability.Stopped.observable_flow_hermitian
#check IsingStability.Stopped.iterate_oscillation_steps
#check IsingStability.Stopped.iterate_oscillation_floor
#check IsingStability.Stopped.iterate_oscillation
#check IsingStability.Stopped.fullPinch_eq_diag
#check IsingStability.Stopped.fullPinch_diag
#check IsingStability.Stopped.fullPinch_fix
#check IsingStability.Stopped.fullPinch_hermitian
#check IsingStability.Stopped.fullPinch_norm
#check IsingStability.Stopped.zero_gen_gkls
#check IsingStability.Stopped.zero_flow_diag
#check IsingStability.Stopped.full_pinch_estimate
#check IsingStability.Stopped.full_pinch_approx
#check IsingStability.Stopped.jordanDiagonal_psd
#check IsingStability.Stopped.jordanDiagonal_hermitian
#check IsingStability.Stopped.jordanDiagonal_trace
#check IsingStability.Stopped.jordanDiagonal_sub
#check IsingStability.Stopped.jordanDiagonal_mul
#check IsingStability.Stopped.jordanDiagonal_contraction
#check IsingStability.Stopped.jordan_parts
#check IsingStability.Stopped.uniform_of_small_large
#check IsingStability.Stopped.state_hermitian
#check IsingStability.Stopped.state_exists
#check IsingStability.Stopped.isClosed_state
#check IsingStability.Stopped.gkls_trace
#check IsingStability.Stopped.state_flow
#check IsingStability.Stopped.replacement_apply
#check IsingStability.Stopped.replacement_state
#check IsingStability.Stopped.projection_of_invariant
#check IsingStability.Stopped.projection_of_limit
#check IsingStability.Stopped.gkls_semigroup
#check IsingStability.Stopped.gkls_replacement
#check IsingStability.Stopped.diagonal_hermitian_compact
#check IsingStability.Stopped.scalar_uniform
#check IsingStability.Stopped.scalar_geometric
#check IsingStability.Stopped.scalar_iterate
#check IsingStability.Stopped.orbit_deriv
#check IsingStability.Stopped.orbit_continuous
#check IsingStability.Stopped.orbit_integrable
#check IsingStability.Stopped.orbit_integral_generator
#check IsingStability.Stopped.fixed_of_generator_zero
#check IsingStability.Stopped.generator_zero_of_fixed
#check IsingStability.Stopped.state_opNorm_le_one
#check IsingStability.Stopped.state_compact
#check IsingStability.Stopped.stationary_iff_generator
#check IsingStability.Stopped.orbitMean_state
#check IsingStability.Stopped.orbitMean_bound
#check IsingStability.Stopped.stationary_exists
#check IsingStability.Stopped.torus_energy_formula
#check IsingStability.Stopped.torusLoss_eq_energy_diff
#check IsingStability.Stopped.gibbsPartition_pos
#check IsingStability.Stopped.gibbsProb_pos
#check IsingStability.Stopped.gibbsProb_sum
#check IsingStability.Stopped.gibbs_state
#check IsingStability.Stopped.gibbs_balance
#check IsingStability.Stopped.gibbs_site
#check IsingStability.Stopped.gibbs_stationary
#check IsingStability.Stopped.zero_mem_traceTests
#check IsingStability.Stopped.traceTests_bdd
#check IsingStability.Stopped.traceNorm_test
#check IsingStability.Stopped.traceNorm_nonneg
#check IsingStability.Stopped.traceNorm_le
#check IsingStability.Stopped.traceNorm_zero
#check IsingStability.Stopped.traceNorm_sub_le
#check IsingStability.Stopped.traceNorm_smul_le
#check IsingStability.Stopped.traceNorm_smul
#check IsingStability.Stopped.traceNorm_psd_le
#check IsingStability.Stopped.traceNorm_jordan
#check IsingStability.Stopped.traceNorm_parts
#check IsingStability.Stopped.traceNorm_attains
#check IsingStability.Stopped.traceNorm_le_hermitian
#check IsingStability.Stopped.traceNorm_spectral
#check IsingStability.Stopped.traceNorm_psd
#check IsingStability.Stopped.traceNorm_state
#check IsingStability.Stopped.opNorm_le_traceNorm
#check IsingStability.Stopped.traceNorm_test_opNorm
#check IsingStability.Stopped.switch_linear_bound
#check IsingStability.Stopped.switch_traceNorm_bound
#check IsingStability.Stopped.perturbWeight_sum
#check IsingStability.Stopped.fixed_perturb_source
#check IsingStability.Stopped.fixed_perturb_norm
#check IsingStability.Stopped.fixed_perturb
#check IsingStability.Stopped.pair_expectation_bound
#check IsingStability.Stopped.pair_test_steps
#check IsingStability.Stopped.pair_test_floor
#check IsingStability.Stopped.pair_mixing_floor
#check IsingStability.Stopped.pair_mixing
#check IsingStability.Stopped.state_distance_le_two
#check IsingStability.Stopped.mixing_bdd
#check IsingStability.Stopped.mixing_test
#check IsingStability.Stopped.mixing_le
#check IsingStability.Stopped.mixing_bounds
#check IsingStability.Stopped.mixingTime_bounds
#check IsingStability.Stopped.ceil_log_target
#check IsingStability.Stopped.pair_mixing_after_steps
#check IsingStability.Stopped.pair_mixing_after_log
#check IsingStability.Stopped.pair_mixing_after_ceil
#check IsingStability.Stopped.mixingTime_le_ceil
#check IsingStability.Stopped.mixingTime_le_log
#check IsingStability.Stopped.isClosed_traceNorm_le
#check IsingStability.Stopped.isClosed_mixing_times
#check IsingStability.Stopped.mixingTime_attained
#check IsingStability.Stopped.mixingTime_le_iff
#check IsingStability.Stopped.mixingDistance_le_iff
#check IsingStability.Stopped.mixingTime_eq_sInf
#check IsingStability.Stopped.mixingDistance_le_of_mixingTime
#check IsingStability.Stopped.psd_as_state
#check IsingStability.Stopped.jordan_decomposition
#check IsingStability.Stopped.hermitian_state_bound
#check IsingStability.Stopped.traceNorm_contract
#check IsingStability.Stopped.traceless_pair_bound
#check IsingStability.Stopped.traceless_bound
#check IsingStability.Stopped.mixing_error_bound
#check IsingStability.Stopped.mixing_step
#check IsingStability.Stopped.mixing_at_successive_times
#check IsingStability.Stopped.mixing_of_limit
#check IsingStability.Stopped.mixing_of_invariant
#check IsingStability.Stopped.mixing_stationary
#check IsingStability.Stopped.DephasingExample.pinch_apply
#check IsingStability.Stopped.DephasingExample.pinch_idem
#check IsingStability.Stopped.DephasingExample.evolve_apply
#check IsingStability.Stopped.DephasingExample.evolve_sub
#check IsingStability.Stopped.DephasingExample.pinch_evolve
#check IsingStability.Stopped.DephasingExample.evolve_convex
#check IsingStability.Stopped.DephasingExample.limit
#check IsingStability.Stopped.DephasingExample.pinch_psd
#check IsingStability.Stopped.DephasingExample.pinch_trace
#check IsingStability.Stopped.DephasingExample.semigroup
#check IsingStability.Stopped.DephasingExample.projection
#check IsingStability.Stopped.DephasingExample.basis_state
#check IsingStability.Stopped.DephasingExample.basis_fixed
#check IsingStability.Stopped.DephasingExample.two_fixed_states
#check IsingStability.Stopped.DephasingExample.coherent_state
#check IsingStability.Stopped.DephasingExample.coherence
#check IsingStability.Stopped.DephasingExample.not_instantaneous
#check IsingStability.Stopped.DephasingExample.successive
#check IsingStability.Stopped.DephasingExample.trace_decay
#check IsingStability.Stopped.DephasingExample.qubit_bound
#check IsingStability.Stopped.DephasingExample.coherent_attains
#check IsingStability.Stopped.DephasingExample.distance
#check IsingStability.Stopped.DephasingExample.successive_equality
#check IsingStability.Stopped.mixingDistance_steps
#check IsingStability.Stopped.mixingDistance_floor
#check IsingStability.Stopped.mixingDistance_of_mixingTime
#check IsingStability.Stopped.mixingDistance_half_decay
#check IsingStability.Stopped.trace_half_steps
#check IsingStability.Stopped.trace_half_distance
#check IsingStability.Stopped.trace_half_floor
#check IsingStability.Stopped.trace_half_traceless
#check IsingStability.Stopped.trace_half_mixing
#check IsingStability.Stopped.decay_limit
#check IsingStability.Stopped.mixing_mono
#check IsingStability.Stopped.mixing_limit
#check IsingStability.Stopped.mixing_of_pair
#check IsingStability.Stopped.mixing_from_trace_half
#check IsingStability.Stopped.mixing_from_Q_half
#check IsingStability.Stopped.unit_flow_power
#check IsingStability.Stopped.observable_flow_one
#check IsingStability.Stopped.centered_pair_test
#check IsingStability.Stopped.pair_from_scalar
#check IsingStability.Stopped.diagonal_to_pair
#check IsingStability.Stopped.reference_pair
#check IsingStability.Stopped.reference_quarter
#check IsingStability.Stopped.gibbs_convergence
#check IsingStability.Stopped.allPerturbations_mono
#check IsingStability.Stopped.traceNorm_triangle
#check IsingStability.Stopped.fixed_perturb_mixing
#check IsingStability.Stopped.fixed_volume_threshold
#check IsingStability.Stopped.fixed_volume_stability
#check IsingStability.Stopped.small_size_estimate
#check IsingStability.Stopped.criterion_of_large
#check IsingStability.Stopped.original_threshold_pos
#check IsingStability.Stopped.finite_size_criterion
#check IsingStability.Stopped.finite_size_criterion_max
#check IsingStability.Stopped.finite_size_criterion_nat
#check IsingStability.Stopped.original_prefactor
#check IsingStability.Stopped.gibbs_time_exists
#check IsingStability.Stopped.gibbs_time_decay

section Matrices
variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]

example (Y : Block U) (hy : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hy.eigenvalues i| := traceNorm_spectral Y hy

example (ρ : Block U) (hρ : IsState ρ) : traceNorm ρ = 1 := traceNorm_state ρ hρ

example (Y : Block U) (hy : Y.IsHermitian) (ht : matrixTrace U Y = 0) :
    ∃ ρ σ : Block U, IsState ρ ∧ IsState σ ∧ Y = (traceNorm Y / 2) • (ρ - σ) :=
  jordan_decomposition Y hy ht

example : ∃ ρ σ : Block U, IsState ρ ∧ IsState σ ∧
    (0 : Block U) = (traceNorm (0 : Block U) / 2) • (ρ - σ) :=
  jordan_decomposition _ Matrix.isHermitian_zero (map_zero _)

example (G : EndBlock U) (hG : ∀ ρ, IsState ρ → IsState (G ρ)) (Y : Block U)
    (hy : Y.IsHermitian) : traceNorm (G Y) ≤ traceNorm Y := traceNorm_contract G hG Y hy

example (S : ℝ → EndBlock U) (X : EndBlock U) (hs : StateSemigroup S)
    (hlim : ∀ ρ, IsState ρ → Tendsto (fun t => S t ρ) atTop (𝓝 (X ρ))) :
    AntitoneOn (mixingDistance S X) (Set.Ici 0) := (mixing_of_limit S X hs hlim).1

example (S : ℝ → EndBlock U) (hs : StateSemigroup S) (σ : Block U) (hσ : IsState σ)
    (hi : ∀ t, 0 ≤ t → S t σ = σ) (s : ℝ) (hu : 0 ≤ s) :
    mixingDistance S (replacement σ) (0+s) ≤
      mixingDistance S (replacement σ) 0 * mixingDistance S (replacement σ) s :=
  (mixing_of_invariant S hs σ hσ hi).2 0 s le_rfl hu

example (D : EndBlock U) (hD : IsGKLS D) : ∃ ρ, IsState ρ ∧ D ρ = 0 := by
  obtain ⟨ρ,hρ⟩ := stationary_exists D hD
  exact ⟨ρ,(stationary_iff_generator _ _).mp hρ⟩

example (D : EndBlock U) (hD : IsGKLS D) (T : ℝ) (hT : 0 < T)
    (h : ∀ ρ σ, IsState ρ → IsState σ →
       traceNorm (EntryFlow.flow D T ρ - EntryFlow.flow D T σ) ≤ 1) :
    ExponentialMixing D 4 (Real.log 2 / T) := mixing_from_trace_half D hD T hT h

end Matrices

open IsingStability.Stopped.DephasingExample in
example (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    mixingDistance (evolve Bool) (pinch Bool) (t+s) =
      mixingDistance (evolve Bool) (pinch Bool) t * mixingDistance (evolve Bool) (pinch Bool) s :=
  successive_equality t s ht hs

example : mixingDistance (DephasingExample.evolve Bool) (DephasingExample.pinch Bool) 0 = 1 := by
  rw [DephasingExample.distance 0 le_rfl,neg_zero,Real.exp_zero]

example (T : ℝ) (hT : 0 < T) : (1/2:ℝ)^⌊T/T⌋₊ = 1/2 := by
  simp [div_self hT.ne']

example (T t : ℝ) (hT : 0 < T) (_ht : 0 ≤ t) (hlt : t < T) : (1/2:ℝ)^⌊t/T⌋₊ = 1 := by
  rw [Nat.floor_eq_zero.mpr ((div_lt_one hT).mpr hlt),pow_zero]

section Tori
variable {d L : ℕ} (D : EndBlock (Spin (TorusSite d L))) (hD : IsGKLS D)
  (T : ℝ) (hT : 0 < T)
  (half : ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
    totalQ (EntryFlow.flow (observableDual D) T O) ≤ (1/2) * totalQ O)

include hD hT half in
example (t : ℝ) (ht : 0 ≤ t) (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤
      4 * ((L^d : ℕ) : ℝ) * (1/2:ℝ)^⌊t/T⌋₊ :=
  pair_mixing_floor D hD T hT half t ht ρ σ hρ hσ

include hD hT half in
example (σ : Block (Spin (TorusSite d L))) (hσ : StationaryState D σ) (a : ℝ) (ha : 0 < a) :
    mixingTime D σ a ≤ (⌈Real.log (4 * ((L^d : ℕ) : ℝ) / a) / Real.log 2⌉₊ : ℝ) * T :=
  mixingTime_le_ceil D hD T hT half σ hσ a ha

example (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    Tendsto (mixingDistance (flowLinear (referenceGen d L J h β 0))
      (replacement (torusGibbs d L J h β))) atTop (𝓝 0) :=
  (gibbs_convergence hl J h β 0 hJ hb le_rfl).2.2

example (hl : 3 ≤ L) (H : ℝ) (hH : 0 < H) :
    ∃ T ε₀ : ℝ, 0 < T ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      AllPerturbations d L 1 0 0 0 ε H 4 (Real.log 2 / T) :=
  (fixed_volume_stability hl 1 0 0 0 zero_le_one le_rfl le_rfl H hH).2

example {b : ℕ} (hd : 0 < d) (R : ℕ) (hb : 2*R+3 ≤ b) (J h β κ H : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hH : 0 < H) (n : ℕ) (hn : 1 ≤ n)
    (hr : R = originalSlope d κ H * n)
    (htest : boxVol d R * (uTorus d b (by omega) J h β n + 6 * Real.exp (-(n:ℝ)) +
      2 * Real.exp (-dephasingRate d J h β κ*n)) ≤ 1/4) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      AllPerturbations d L J h β κ ε H (8 * ((L^d : ℕ) : ℝ)) c :=
  (finite_size_criterion_nat hd R hb J h β κ hJ hβ hk H hH n hn hr htest).uniform

end Tori

-- At the comparison cutoff the explicit threshold applies, one site below it
-- only the positive fixed-volume constants are used.
example {d R : ℕ} {J h β κ H T ε₀ : ℝ}
    (q : CriterionConclusion d R J h β κ H T ε₀) :
    SizeEstimate d (2*R+3) J h β κ H ε₀ (Real.log 2 / T) :=
  q.large _ le_rfl ε₀ q.positive.1.le le_rfl

example (d R : ℕ) (hr : 4 ≤ R) (J h β κ H : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) (hH : 0 < H) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ →
      SizeEstimate d (2*R+2) J h β κ H ε c :=
  small_size_estimate (by omega) J h β κ hJ hβ hk H hH

-- The identity dynamics has all states fixed. A fixed replacement still works.
example (σ : Block Bool) (hσ : IsState σ) :
    SuccessiveMixing (fun _ => (1 : EndBlock Bool)) (replacement σ) := by
  have hs : StateSemigroup (fun _ => (1 : EndBlock Bool)) :=
    ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ h => h⟩
  exact mixing_of_invariant _ hs σ hσ (fun _ _ => rfl)
