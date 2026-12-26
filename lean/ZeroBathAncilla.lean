import ZeroBathPinch
import BallGeneratorRelabel
import Ancilla

/-! # Full trace norm contraction with coherent ancillary indices -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

open scoped Matrix.Norms.L2Operator

theorem zeroBath_label_trace {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]
    (p : V → W) (M : Block V) :
    traceNorm (labelPinch p (Finset.univ.image p) M) ≤ traceNorm M := by
  apply traceNorm_le
  intro O hO
  have he : matrixTrace V (labelPinch p (Finset.univ.image p) M * O) =
      matrixTrace V (M * labelPinch p (Finset.univ.image p) O) := by
    simp only [matrixTrace_apply,Matrix.mul_apply,labelPinch_image]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : p x = p y <;> simp [h,eq_comm (a := p y)]
  rw [he]
  exact traceNorm_test _ _ ((labelPinch_norm p _ _).trans hO)

variable (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × Spin (TorusSite d L)))

theorem zeroBath_amp_pinched : traceNorm (amp A (zeroBathPinch J h i) M) ≤ traceNorm M := by
  let p (x : A × Spin (TorusSite d L)) := zeroBathLabel J h i x.2
  have he : amp A (zeroBathPinch J h i) M = labelPinch p (Finset.univ.image p) M := by
    ext x y
    rw [amp_apply,zeroBathPinch_apply,labelPinch_image]
    rfl
  rw [he]
  exact zeroBath_label_trace _ _

theorem zeroBath_amp_flipped : traceNorm (amp A (zeroBathFlip J h i) M) =
    traceNorm (amp A (zeroBathPinch J h i) M) := by
  let e := Equiv.prodCongr (Equiv.refl A) (fullFlip i)
  have he : amp A (zeroBathFlip J h i) M =
      relabelBlock e.symm (amp A (zeroBathPinch J h i) M) := by
    ext x y
    rw [amp_apply,zeroBathFlip,LinearMap.comp_apply,spinAd_X_apply,relabelBlock_apply,amp_apply]
    rfl
  rw [he,traceNorm_relabel]

end
end IsingStability.Stopped
