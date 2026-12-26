import ZeroBathExact
import CoverLabels

/-! # Exact local profile and strict slack at the uniform cover time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

variable (hL : 3 ≤ L) (hJ : 0 < J)
include hL hJ

theorem zeroBath_capacity (t : ℝ) (ht : 0 ≤ t)
    (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × Spin (TorusSite d L))) :
    let a := Real.exp (-t/2)
    traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) M) ≤ (2*a-(2*a-a^2)/(↑(2*(2*d+1)):ℝ)) * traceNorm M := by
  have hu := zeroBath_finite J h i t ht A M
  rw [zeroBathLabels,coverLabel_card J h i hL hJ] at hu
  exact hu

theorem zeroBath_diamond_torus (t : ℝ) (ht : 0 ≤ t) :
    let a := Real.exp (-t/2)
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) =
      2*a-(2*a-a^2)/(↑(2*(2*d+1)):ℝ) := by
  have he := zeroBath_diamond_exact J h i t ht
  rw [zeroBathLabels,coverLabel_card J h i hL hJ] at he
  exact he

theorem zeroBath_uniform_slack :
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) (2*Real.log 4) - zeroBathLimit J h i) =
      1/2-7/(16*(↑(2*(2*d+1)):ℝ)) ∧
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) (2*Real.log 4) - zeroBathLimit J h i) <
      1/2 := by
  rw [zeroBath_diamond_torus J h i hL hJ _ zeroBath_shorter.1.le,zeroBath_factor 4 (by norm_num)]
  have he : (2:ℝ)*4⁻¹-(2*4⁻¹-(4⁻¹)^2)/(↑(2*(2*d+1)):ℝ) =
      1/2-7/(16*(↑(2*(2*d+1)):ℝ)) := by ring
  exact ⟨he,he.trans_lt (sub_lt_self _ (by positivity))⟩

end
end IsingStability.Stopped
