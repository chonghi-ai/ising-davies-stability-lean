import ZeroBathWitness

/-! # Expectation and reflection test for a representative state -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype V] [DecidableEq V] (r : A → V)

omit [DecidableEq A] [Nonempty A] in
theorem zeroBathState_pair (O : Block (A × V)) :
    matrixTrace _ (O * zeroBathState r) =
      ∑ a, ∑ b, O (a,r a) (b,r b) * (Fintype.card A:ℂ)⁻¹ := by
  rw [matrixTrace_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,zeroBathState_apply]
  rw [Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) ?_]
  · simp [mul_ite]
  intro x _ h
  simp [Ne.symm h]

theorem zeroBathState_reflection [Nonempty V] :
    ‖(2:ℝ) • zeroBathState r - 1‖ ≤ 1 := by
  let P := zeroBathState r
  let T := (2:ℝ) • P - 1
  have h : T.conjTranspose = T := by
    rw [show T = (2:ℝ) • P - 1 from rfl,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,star_trivial (2:ℝ)]
    rw [show P.conjTranspose = P from (zeroBathState_state r).1.1]
  have ht : T*T = 1 := by
    rw [show T = (2:ℝ) • P - 1 from rfl,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,show P*P = P from zeroBathState_sq r]
    module
  change ‖T‖ ≤ 1
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,sq,← CStarRing.norm_star_mul_self,
    Matrix.star_eq_conjTranspose,h,ht,norm_one,one_pow]

theorem zeroBathState_lower [Nonempty V] (O : Block (A × V)) (hO : matrixTrace _ O = 0)
    (b : ℝ) (hb : matrixTrace _ (O * zeroBathState r) = (b:ℂ)) :
    2*b ≤ traceNorm O := by
  have h := traceNorm_test O _ (zeroBathState_reflection r)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,map_sub,map_smul,hO,sub_zero,hb,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Complex.norm_real,Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self b) (by norm_num : (0:ℝ) ≤ 2)).trans h

end
end IsingStability.Stopped
