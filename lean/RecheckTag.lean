import RecheckFlat

/-! # Reflection bound and two expectations for flip-separated representatives -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

theorem projection_reflect {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (P : Block W) (hP : IsState P) (hs : P * P = P) :
    ‖(2:ℝ) • P - 1‖ ≤ 1 := by
  let T := (2:ℝ) • P - 1
  have h : T.conjTranspose = T := by
    rw [show T = (2:ℝ) • P - 1 from rfl,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,star_trivial (2:ℝ),hP.1.1]
  have ht : T*T = 1 := by
    rw [show T = (2:ℝ) • P - 1 from rfl,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,hs]
    module
  change ‖T‖ ≤ 1
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,sq,← CStarRing.norm_star_mul_self,
    Matrix.star_eq_conjTranspose,h,ht,norm_one,one_pow]

theorem projection_test {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (P : Block W) (hP : IsState P) (hs : P * P = P)
    (O : Block W) (hO : matrixTrace _ O = 0)
    (b : ℝ) (hb : matrixTrace _ (O * P) = (b:ℂ)) :
    2*b ≤ traceNorm O := by
  have h := traceNorm_test O _ (projection_reflect P hP hs)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,map_sub,map_smul,hO,sub_zero,hb,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Complex.norm_real,Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self b) (by norm_num : (0:ℝ) ≤ 2)).trans h

variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)
    {I A : Type} [Fintype I] [Fintype A] (r : I → A × Spin (TorusSite d L))
    (hl : Function.Injective (fun j => zeroBathLabel J h i (r j).2))
    (hf : ∀ j, ((r j).1,fullFlip i (r j).2) ∉ Set.range r)

include hl

omit [Fintype I] [Fintype A] in
theorem tagged_injective : Function.Injective r := by
  intro j k hh
  exact hl (congrArg (fun p => zeroBathLabel J h i p.2) hh)

include hf in
theorem tagged_flip_expect :
    matrixTrace _ (amp A (zeroBathFlip J h i) (flatState r) * flatState r) = 0 := by
  rw [flatState_pair r (tagged_injective J h i r hl)]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  rw [amp_apply,zeroBathFlip_apply,ampBlock_apply,flatState_entry,ite_eq_right (hf j),
    ite_self,zero_mul]

theorem tagged_pinch_expect [Nonempty I] :
    matrixTrace _ (amp A (zeroBathPinch J h i) (flatState r) * flatState r) =
      (Fintype.card I : ℂ)⁻¹ := by
  rw [flatState_pair r (tagged_injective J h i r hl)]
  have he (j k : I) : zeroBathLabel J h i (r j).2 = zeroBathLabel J h i (r k).2 ↔ j = k :=
    hl.eq_iff
  simp only [amp_apply,zeroBathPinch_apply,he,ampBlock_apply,Prod.mk.eta,flatState_at,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,↓reduceIte]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end
end IsingStability.Stopped
