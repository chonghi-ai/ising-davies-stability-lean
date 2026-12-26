import ZeroBathWitnessPair

/-! # Evaluation of the pinching and the flipped pinching on representatives -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

variable {A : Type} [Fintype A]
    (r : A → Spin (TorusSite d L)) (hr : Function.Injective (zeroBathLabel J h i ∘ r))

theorem zeroBath_transfer_trace (M : Block (A × Spin (TorusSite d L))) :
    matrixTrace _ (amp A (zeroBathPinch J h i) M) = matrixTrace _ M ∧
    matrixTrace _ (amp A (zeroBathFlip J h i) M) = matrixTrace _ M := by
  simp only [matrixTrace_apply,Fintype.sum_prod_type,amp_apply,zeroBathPinch_apply,
    zeroBathFlip_apply,ampBlock_apply,↓reduceIte,true_and]
  exact Finset.sum_congr rfl fun a _ => (fullFlip i).sum_comp (fun x => M (a,x) (a,x))

theorem zeroBath_flip_expect :
    matrixTrace _ (amp A (zeroBathFlip J h i) (zeroBathState r) * zeroBathState r) = 0 := by
  rw [zeroBathState_pair]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hne : r a ≠ fullFlip i (r a) := by
    intro he
    have hf := congrFun he i
    simp [fullFlip] at hf
  rw [amp_apply,zeroBathFlip_apply,ampBlock_apply,zeroBathState_apply,ite_eq_right hne,
    ite_self,zero_mul]

include hr in
theorem zeroBath_pinch_expect [DecidableEq A] [Nonempty A] :
    matrixTrace _ (amp A (zeroBathPinch J h i) (zeroBathState r) * zeroBathState r) =
      (Fintype.card A : ℂ)⁻¹ := by
  rw [zeroBathState_pair]
  have he (a b : A) : zeroBathLabel J h i (r a) = zeroBathLabel J h i (r b) ↔ a = b :=
    hr.eq_iff
  simp only [amp_apply,zeroBathPinch_apply,he,ampBlock_apply,zeroBathState_apply,↓reduceIte,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end
end IsingStability.Stopped
