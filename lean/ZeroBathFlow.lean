import ZeroBathProjection
import RegionSharp

/-! # All three spectral summands and their decay rates -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

theorem zeroBath_split (M : Block (Spin (TorusSite d L))) :
    zeroBathLimit J h i M + zeroBathOdd J h i M +
      (M - zeroBathPinch J h i M) = M := by
  rw [zeroBathLimit_apply,zeroBathOdd_apply]
  module

theorem zeroBath_eigen (M : Block (Spin (TorusSite d L))) :
    torusSiteGen J h 0 0 i (zeroBathLimit J h i M) = (0:ℝ) • zeroBathLimit J h i M ∧
    torusSiteGen J h 0 0 i (zeroBathOdd J h i M) = (-1:ℝ) • zeroBathOdd J h i M ∧
    torusSiteGen J h 0 0 i (M - zeroBathPinch J h i M) =
      (-1/2:ℝ) • (M - zeroBathPinch J h i M) := by
  refine ⟨?_,?_,?_⟩
  · rw [zeroBath_gen,zeroBathLimit_flip,sub_self,smul_zero,zero_smul]
  · rw [zeroBath_gen,zeroBathOdd_apply,map_smul,map_sub,zeroBathFlip_pinched,zeroBathFlip_sq]
    module
  rw [zeroBath_gen,map_sub,zeroBathFlip_pinched]
  module

theorem zeroBath_flow (t : ℝ) (M : Block (Spin (TorusSite d L))) :
    EntryFlow.flow (torusSiteGen J h 0 0 i) t M =
      zeroBathLimit J h i M + Real.exp (-t) • zeroBathOdd J h i M +
        Real.exp (-t/2) • (M - zeroBathPinch J h i M) := by
  obtain ⟨h0,h1,h2⟩ := zeroBath_eigen J h i M
  rw [← flowLinear_apply]
  conv_lhs => rw [← zeroBath_split J h i M]
  rw [map_add,map_add,region_eigen_flow _ _ _ h0,region_eigen_flow _ _ _ h1,
    region_eigen_flow _ _ _ h2,zero_mul,Real.exp_zero,one_smul,neg_one_mul,
    show (-1/2:ℝ)*t = -t/2 by ring]

theorem zeroBath_flow_error (t : ℝ) (M : Block (Spin (TorusSite d L))) :
    let a := Real.exp (-t/2)
    EntryFlow.flow (torusSiteGen J h 0 0 i) t M - zeroBathLimit J h i M =
      a • (M - ((1-a/2) • zeroBathPinch J h i M + (a/2) • zeroBathFlip J h i M)) := by
  have he : Real.exp (-t) = Real.exp (-t/2)^2 := by
    rw [sq,←Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [zeroBath_flow,he,zeroBathOdd_apply]
  module

end
end IsingStability.Stopped
