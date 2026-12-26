import BDMatrixNorm

/-! # Exact eigenvalue interval and Euclidean operator norm -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Matrix.Norms.L2Operator

theorem bd_eigen_rayleigh {U : Type} [Fintype U] [DecidableEq U] {M : Matrix U U ℝ}
    (hs : M.IsHermitian) (i : U) :
    let x := (hs.eigenvectorBasis i).ofLp
    x ⬝ᵥ x = 1 ∧ x ⬝ᵥ M.mulVec x = hs.eigenvalues i := by
  have he := hs.eigenvectorBasis.norm_eq_one i
  have hn := EuclideanSpace.norm_sq_eq (hs.eigenvectorBasis i)
  rw [he,one_pow] at hn
  simp only [Real.norm_eq_abs,sq_abs] at hn
  simp only [sq] at hn
  exact ⟨hn.symm, by rw [hs.eigenvalues_eq,star_trivial]; rfl⟩

theorem BDAdmissible.norm_le_one {U : Type} [Fintype U] [DecidableEq U]
    {M : Matrix U U ℝ} (h : BDAdmissible M) : ‖M‖ ≤ 1 := by
  let hs := h.positive.isHermitian
  let W := hs.eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ hs.eigenvalues : U → ℝ)
  have hu : ‖M‖ = ‖D‖ := by
    rw [show M = Unitary.conjStarAlgAut ℝ _ W D from hs.spectral_theorem]
    exact (CStarRing.norm_mul_coe_unitary ((W : Matrix U U ℝ) * D) (star W)).trans
      (CStarRing.norm_coe_unitary_mul W D)
  rw [hu,show ‖D‖ = ‖(RCLike.ofReal ∘ hs.eigenvalues : U → ℝ)‖ from Matrix.l2_opNorm_diagonal _]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hlo := h.positive.posSemidef.dotProduct_mulVec_nonneg (hs.eigenvectorBasis i).ofLp
  have hup := h.upper.dotProduct_mulVec_nonneg (hs.eigenvectorBasis i).ofLp
  obtain ⟨hn,he⟩ := bd_eigen_rayleigh hs i
  rw [star_trivial, he] at hlo
  rw [star_trivial,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,hn,he] at hup
  rw [Function.comp_apply,RCLike.norm_ofReal,abs_of_nonneg hlo]
  exact sub_nonneg.mp hup

variable {d L : ℕ} (J : ℝ) (I : Finset (TorusSite d L))

theorem bdMatrix_spectrum (hl : 3 ≤ L) (hJ : 0 ≤ J) :
    spectrum ℝ (bdMatrix J I) ⊆ Set.Icc (1+4*d*J)⁻¹ 1 := by
  let hs := bdMatrix_hermitian J I
  rw [hs.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  obtain ⟨hn,he⟩ := bd_eigen_rayleigh hs i
  have h := bdMatrix_interval J I hl hJ (hs.eigenvectorBasis i).ofLp
  rwa [hn,mul_one,he] at h

end
end IsingStability.Stopped

