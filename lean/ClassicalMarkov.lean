import ClassicalKernel
import HeatDistance

/-!
# Stochasticity, stationarity, and the comparison of the two distances

A row of the heat-bath kernel is the diagonal of the quantum evolution
from a basis state. We use the reference generator with zero additional
dephasing since its action on diagonal tests is independent of that rate.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

theorem heat_diag_single {U : Type} [DecidableEq U] (x : U) :
    heatDiag (Pi.single x 1) = Matrix.single x x (1:ℂ) := by
  ext i j
  by_cases hi : i = x <;> by_cases hj : j = x <;> by_cases he : i = j <;>
    simp_all [heatDiag, Pi.single_apply, Matrix.single_apply] <;> exact Ne.symm (by assumption)

theorem classical_kernel_eq (t : ℝ) (x y : Spin (TorusSite d L)) :
    (classicalKernel J h β t x y : ℂ) =
      EntryFlow.flow (referenceGen d L J h β 0) t (Matrix.single x x 1) y y := by
  let D := referenceGen d L J h β 0
  have hD : IsGKLS D := zero_gen_gkls J h β 0 le_rfl
  have he := trace_flow_dual_real D hD t (Matrix.single x x 1) (heatDiag (Pi.single y 1))
  rw [flowDual_eq_exp D hD, matrixTrace_single_mul] at he
  unfold D at he
  rw [reference_diagonal_flow, heat_diag_single, matrixTrace_mul_comm,
    matrixTrace_single_mul, heatDiag, Matrix.diagonal_apply_eq] at he
  exact he.symm

theorem classical_kernel_nonneg (t : ℝ) (ht : 0 ≤ t) (x y : Spin (TorusSite d L)) :
    0 ≤ classicalKernel J h β t x y := by
  have hs := state_flow (referenceGen d L J h β 0) (zero_gen_gkls J h β 0 le_rfl)
    t ht _ (heat_point_state x)
  have hq := psd_diag_nonneg hs.1 y
  rwa [← classical_kernel_eq J h β t x y, Complex.ofReal_re] at hq

theorem classical_kernel_sum (t : ℝ) (x : Spin (TorusSite d L)) :
    ∑ y, classicalKernel J h β t x y = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp only [classical_kernel_eq]
  exact (gkls_trace (referenceGen d L J h β 0) (zero_gen_gkls J h β 0 le_rfl)
    t _).trans (heat_point_state x).2

theorem classical_gibbs_at (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) (y : Spin (TorusSite d L)) :
    ∑ x, gibbsProb J h β x * classicalKernel J h β t x y = gibbsProb J h β y := by
  let D := referenceGen d L J h β 0
  let σ := torusGibbs d L J h β
  have hD : IsGKLS D := zero_gen_gkls J h β 0 le_rfl
  have hs : StationaryState D σ := gibbs_stationary hl J h β 0 le_rfl
  have he := trace_flow_dual_real D hD t σ (heatDiag (Pi.single y 1))
  rw [hs.2 t ht, flowDual_eq_exp D hD] at he
  unfold D σ at he
  rw [reference_diagonal_flow, heat_gibbs_trace, heat_gibbs_trace] at he
  have he' := Complex.ofReal_injective he.symm
  simpa [classicalKernel, Pi.single_apply] using he'

theorem classical_tv_le_distance (hl : 3 ≤ L) (κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (x : Spin (TorusSite d L)) :
    2 * classicalTV J h β t x ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t := by
  obtain ⟨f,hf,he⟩ := classical_tv_attains J h β t x
  rw [← he]
  exact (le_abs_self _).trans (heat_test_bound hl J h β κ t hk ht f hf x)

theorem classical_time_attained (hl : 3 ≤ L) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (a : ℝ) (ha : 0 < a) :
    0 ≤ classicalTime d L J h β a ∧
      ∀ x : Spin (TorusSite d L), classicalTV J h β (classicalTime d L J h β a) x ≤ a := by
  obtain ⟨s,hs,hb⟩ := gibbs_time_exists (d := d) hl J h β 0 hJ hβ le_rfl (2*a) (by positivity)
  have he (x : Spin (TorusSite d L)) : classicalTV J h β s x ≤ a := by
    linarith only [(classical_tv_le_distance J h β hl 0 s le_rfl hs x).trans hb]
  exact (classical_time_closed (d := d) (L := L) J h β a).csInf_mem ⟨s,hs,he⟩ ⟨0, fun _ h => h.1⟩

end
end IsingStability.Stopped
