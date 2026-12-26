import HeatDiagonal
import TorusTime

/-!
# Equation (2.4) from testing two initial states

Use the full trace norm. Each of the two one-site means is within
the quantum distance of the same Gibbs expectation. The factor one
half in the heat gap cancels the two errors.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

section Tests
variable {U : Type} [Fintype U] [DecidableEq U]

theorem heat_diag_norm (f : U → ℝ) : ‖heatDiag f‖ = ‖f‖ := by
  rw [heatDiag, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i => ?_
    rw [Complex.norm_real]
    exact norm_le_pi_norm f i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [← Complex.norm_real]
    exact norm_le_pi_norm (fun j => (f j : ℂ)) i

theorem heat_point_state (x : U) : IsState (Matrix.single x x (1:ℂ)) := by
  let v := fun i : U => if i = x then (1:ℂ) else 0
  have e : Matrix.single x x (1:ℂ) = pureBlock v := by
    ext i j
    by_cases hi : i = x <;> by_cases hj : j = x <;>
      simp [pureBlock_apply, Matrix.single_apply, v, hi, hj] <;> grind
  rw [e]
  exact ⟨pureBlock_psd _, by simp [pureBlock_trace, v, apply_ite star]⟩

end Tests

variable {d L : ℕ}

theorem heat_gibbs_trace (J h β : ℝ) (f : Spin (TorusSite d L) → ℝ) :
    matrixTrace _ (torusGibbs d L J h β * heatDiag f) =
      ((∑ y, gibbsProb J h β y * f y : ℝ) : ℂ) := by
  simp only [torusGibbs, heatDiag, matrixTrace_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul]

theorem heat_test_bound (hl : 3 ≤ L) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (f : Spin (TorusSite d L) → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : Spin (TorusSite d L)) :
    |evolveAt (heatQ (torusProb J h β)) t f x - ∑ y, gibbsProb J h β y * f y| ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t := by
  let D := referenceGen d L J h β κ
  let σ := torusGibbs d L J h β
  have hD : IsGKLS D := zero_gen_gkls J h β κ hk
  have hσ : StationaryState D σ := gibbs_stationary hl J h β κ hk
  have hρ := heat_point_state x
  have hb := mixing_test _ _ (gkls_semigroup D hD) (gkls_replacement D hD σ hσ) t ht _ hρ
  rw [flowLinear_apply, replacement_state σ _ hρ] at hb
  have hn : ‖heatDiag f‖ ≤ 1 := by
    rw [heat_diag_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (Real.norm_eq_abs _).le.trans (hf i)
  have hh := (traceNorm_test _ (heatDiag f) hn).trans hb
  rw [Matrix.sub_mul, map_sub, trace_flow_dual_real D hD, flowDual_eq_exp D hD,
    matrixTrace_single_mul] at hh
  unfold D σ at hh
  rw [reference_diagonal_flow, heat_gibbs_trace, heatDiag, Matrix.diagonal_apply_eq,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

theorem heat_gap_le_distance (hl : 3 ≤ L) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (i : TorusSite d L) :
    heatGap (torusProb J h β) t i ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t := by
  have hi : ∀ x, |spinObs i x| ≤ 1 := by
    intro x
    simp only [spinObs, spinSign]
    split <;> norm_num
  have hplus := (abs_le.mp (heat_test_bound hl J h β κ t hk ht (spinObs i) hi (fun _ => true))).2
  have hminus := (abs_le.mp (heat_test_bound hl J h β κ t hk ht (spinObs i) hi (fun _ => false))).1
  unfold heatGap
  linarith only [hplus,hminus]

theorem uTorus_le_distance (d L : ℕ) (hl : 3 ≤ L) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t) :
    uTorus d L hl J h β t ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t :=
  heat_gap_le_distance hl J h β κ t hk ht _

end
end IsingStability.Stopped
