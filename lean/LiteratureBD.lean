import Corollary82

/-! # Matching the nonnegative-test, maximal-row convention of BD (1.7) -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

open scoped Matrix.Norms.L2Operator

def BDRootInput : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] (M : Matrix U U ℝ),
  M.IsSymm → (∀ i j, i ≠ j → M i j ≤ 0) → M.PosDef → ‖M‖ ≤ 1 →
  ∀ b : ℝ, 0 < b → ∀ f : U → ℝ, ∀ G : Spin U → ℝ, (∀ x, 0 ≤ G x) →
    let p := bdLaw M b f
    let s := Finset.univ.sup' Finset.univ_nonempty (bdRow (bdLaw M b 0))
    (∑ x, p x * (G x * Real.log (G x))) - (∑ x,p x * G x)*Real.log (∑ x,p x * G x) ≤
      (1/2 + b * Real.exp (2*b*s)) * ∑ x,p x * flipSquare (fun y => Real.sqrt (G y)) x

theorem flipSquare_abs {U : Type} [Fintype U] [DecidableEq U] (F : Spin U → ℝ) (x : Spin U) :
    flipSquare (fun y => |F y|) x ≤ flipSquare F x := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact sq_le_sq.mpr (abs_abs_sub_abs_le _ _)

theorem BDRootInput.toBD (H : BDRootInput) : BDInput := by
  intro U iU jU kU M hM b hb χ hχ f F
  have h0 := H M hM.symmetric hM.off hM.positive hM.norm_le_one b hb f
    (fun x => F x ^ 2) (fun _ => sq_nonneg _)
  simp only [Real.sqrt_sq_eq_abs] at h0
  have hs := (Finset.sup'_le_iff Finset.univ_nonempty (bdRow (bdLaw M b 0))).mpr
    (fun i _ => hχ i)
  unfold bdGamma
  rw [inv_mul_le_iff₀ (by positivity)]
  refine h0.trans (mul_le_mul (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs (by positivity))) hb.le)) ?_ ?_ (by positivity))
  · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (flipSquare_abs F x)
      (by unfold bdLaw bdNormalize; positivity)
  · exact Finset.sum_nonneg fun x _ => mul_nonneg
      (by unfold bdLaw bdNormalize; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end
end IsingStability.Stopped

