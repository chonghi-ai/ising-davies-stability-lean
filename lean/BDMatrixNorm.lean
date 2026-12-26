import BDMatrixAdj

/-! # Admissibility and both quadratic bounds for the normalized interaction -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

structure BDAdmissible {U : Type} [DecidableEq U] (M : Matrix U U ℝ) : Prop where
  symmetric : M.IsSymm
  off : ∀ i j, i ≠ j → M i j ≤ 0
  positive : M.PosDef
  upper : (1 - M).PosSemidef

variable {d L : ℕ} (J : ℝ) (I : Finset (TorusSite d L))

def bdMatrix : Matrix ↥I ↥I ℝ :=
  (1 + 4*d*J)⁻¹ • ((1 + 2*d*J) • (1 : Matrix ↥I ↥I ℝ) - J • bdAdj I)

theorem bdMatrix_hermitian : (bdMatrix J I).IsHermitian := by
  have hm : (bdAdj I).IsHermitian := Matrix.IsHermitian.ext (fun i j => by
    rw [star_trivial, bdAdj_symm I j i])
  exact ((Matrix.isHermitian_one.smul (star_trivial _)).sub (hm.smul (star_trivial _))).smul
    (star_trivial _)

theorem bdMatrix_quadratic (x : ↥I → ℝ) :
    x ⬝ᵥ (bdMatrix J I).mulVec x =
      ((1+2*d*J) * (x ⬝ᵥ x) - J * (x ⬝ᵥ (bdAdj I).mulVec x)) / (1+4*d*J) := by
  simp only [bdMatrix, Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    dotProduct_smul,dotProduct_sub,smul_eq_mul]
  ring

theorem bdMatrix_interval (hl : 3 ≤ L) (hJ : 0 ≤ J) (x : ↥I → ℝ) :
    (1+4*d*J)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (bdMatrix J I).mulVec x ∧
      x ⬝ᵥ (bdMatrix J I).mulVec x ≤ x ⬝ᵥ x := by
  have hp : 0 < 1+4*d*J := by positivity
  obtain ⟨hl',hr'⟩ := abs_le.mp (bdAdj_quadratic I hl x)
  rw [bdMatrix_quadratic,inv_mul_eq_div]
  exact ⟨(div_le_div_iff_of_pos_right hp).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hr' hJ]),
    (div_le_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_left hl' hJ])⟩

theorem bdMatrix_lower (hl : 3 ≤ L) (hJ : 0 ≤ J) :
    (bdMatrix J I - (1+4*d*J)⁻¹ • (1 : Matrix ↥I ↥I ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((bdMatrix_hermitian J I).sub (Matrix.isHermitian_one.smul (star_trivial _))) (fun x => ?_)
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact sub_nonneg.mpr (bdMatrix_interval J I hl hJ x).1

theorem bdMatrix_admissible (hl : 3 ≤ L) (hJ : 0 ≤ J) : BDAdmissible (bdMatrix J I) := by
  have hs := bdMatrix_hermitian J I
  refine ⟨hs.isSymm,?_, Matrix.PosDef.of_dotProduct_mulVec_pos hs ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hs) ?_⟩
  · intro i j hne
    simp only [bdMatrix, Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply_ne hne,
      smul_eq_mul,mul_zero,zero_sub]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (mul_nonneg hJ ?_))
    by_cases h : j.val ∈ torusNbr i.val <;> simp [bdAdj,h]
  · intro x hx
    rw [star_trivial]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hp : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
    exact lt_of_lt_of_le (mul_pos (by positivity) hp) (bdMatrix_interval J I hl hJ x).1
  · intro x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec,dotProduct_sub]
    exact sub_nonneg.mpr (bdMatrix_interval J I hl hJ x).2

end
end IsingStability.Stopped

