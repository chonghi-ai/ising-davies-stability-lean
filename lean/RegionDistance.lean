import RegionFiber
import FixedPerturb
import HeatDistance

/-! # Trace-norm control and the sharp classical lower bound -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical

open Filter Topology

theorem block_limit_of_traceNorm {U : Type} [Fintype U] [DecidableEq U]
    (B : ℝ → Block U) (M : Block U)
    (ht : Tendsto (fun t => traceNorm (B t - M)) atTop (𝓝 0)) :
    Tendsto B atTop (𝓝 M) := by
  have he (i j : U) : Tendsto (fun t => B t i j) atTop (𝓝 (M i j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (show Tendsto (fun t => ‖(Matrix.single j i 1 : Block U)‖ * traceNorm (B t - M))
        atTop (𝓝 0) by simpa using ht.const_mul ‖(Matrix.single j i 1 : Block U)‖)
    have hi := traceNorm_test_opNorm (B t - M) (Matrix.single j i 1)
    rwa [matrixTrace_mul_comm,matrixTrace_single_mul,Matrix.sub_apply] at hi
  have hs := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    fun j _ => (he i j).smul_const (Matrix.single i j (1:ℂ)))
  simpa only [← block_decompose] using hs

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

theorem regionDistance_lower (hl : 3 ≤ L) (hk : 0 ≤ κ)
    (hx : StateProjection (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A p))
    (t : ℝ) (ht : 0 ≤ t) :
    2 * frozenWorst J h β A t ≤
      mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A p) t := by
  have hD := regionSubsystem_gkls J h β κ A hk
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine frozenWorst_le J h β A t _ fun τ x => ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  obtain ⟨f,hf,he⟩ := frozenTV_attains J h β (activeSites A) τ t x
  let σ := regionJoin A τ x
  let O := heatDiag (fun j => f (regionInside A j))
  have hn : ‖O‖ ≤ 1 := by
    unfold O
    rw [heat_diag_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (Real.norm_eq_abs _).le.trans (hf _)
  have hb := mixing_test _ _ (gkls_semigroup _ hD) hx t ht _ (heat_point_state σ)
  have hh := (traceNorm_test _ O hn).trans hb
  have hg := frozenGibbs_of_field J h β _ (regionExtend A σ) τ (regionField_join A τ x) hl
  rw [flowLinear_apply,Matrix.sub_mul,map_sub,trace_flow_dual_real _ hD,flowDual_eq_exp _ hD,
    regionXi_trace,matrixTrace_single_mul,matrixTrace_single_mul,sectorTest_apply,ite_eq_left rfl,
    hg] at hh
  unfold σ at hh
  rw [regionFlow_paired J h β κ A τ τ rfl (.inr rfl) O t x] at hh
  simp only [O,heatDiag,Matrix.diagonal_apply_eq,regionWrite,regionInside_join,
    Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hh
  rw [frozenKernel_test] at he
  rw [← he]
  exact (le_abs_self _).trans hh

end
end IsingStability.Stopped

