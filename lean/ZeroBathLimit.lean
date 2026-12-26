import ZeroBathFlow
import MixingResult

/-! # Existence and invariance of the infinite-time limit -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

open scoped Matrix.Norms.L2Operator
open Filter Topology

theorem zeroBath_tendsto (M : Block (Spin (TorusSite d L))) :
    Tendsto (fun t => EntryFlow.flow (torusSiteGen J h 0 0 i) t M)
      atTop (𝓝 (zeroBathLimit J h i M)) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [one_mul,neg_one_mul] using decay_limit 1 1 zero_lt_one
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t/2)) atTop (𝓝 0) := by
    simpa only [one_mul,show ∀ t : ℝ, -(1/2:ℝ)*t = -t/2 from fun t => by ring] using
      decay_limit 1 (1/2) (by norm_num)
  simpa only [zeroBath_flow,zero_smul,add_zero] using
    ((tendsto_const_nhds (x := zeroBathLimit J h i M)).add
      (h1.smul_const (zeroBathOdd J h i M))).add (h2.smul_const (M-zeroBathPinch J h i M))

theorem zeroBath_dual_tendsto (M : Block (Spin (TorusSite d L))) :
    Tendsto (fun t => flowDual (torusSiteGen J h 0 0 i) t M)
      atTop (𝓝 (zeroBathLimit J h i M)) := by
  simp only [zeroBath_flow_dual]
  exact zeroBath_tendsto J h i M

theorem zeroBath_fixed (t : ℝ) (M : Block (Spin (TorusSite d L))) :
    EntryFlow.flow (torusSiteGen J h 0 0 i) t (zeroBathLimit J h i M) = zeroBathLimit J h i M := by
  rw [← flowLinear_apply,region_eigen_flow _ _ _ (zeroBath_eigen J h i M).1,
    zero_mul,Real.exp_zero,one_smul]

end
end IsingStability.Stopped
