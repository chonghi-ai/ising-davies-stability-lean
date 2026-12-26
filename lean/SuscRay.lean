import MSWGap

/-! # A real spectral bound on the orthogonal complement of low modes -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem basis_dot (hs : A.IsHermitian) (x y : V → ℝ) :
    (∑ i, (x ⬝ᵥ (hs.eigenvectorBasis i).ofLp) * ((hs.eigenvectorBasis i).ofLp ⬝ᵥ y)) =
      x ⬝ᵥ y := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    mul_comm] using hs.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 x)

theorem rayleigh (hs : A.IsHermitian) (c : ℝ) (x : V → ℝ)
    (hh : ∀ r : ℝ, r < c → ∀ v : V → ℝ, v ≠ 0 → A *ᵥ v = r • v → v ⬝ᵥ x = 0) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [← basis_dot hs x x,← basis_dot hs x (A *ᵥ x),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hs.mulVec_eigenvectorBasis i
  have hs' : Aᵀ = A := hs.isSymm
  rw [dotProduct_mulVec,← mulVec_transpose,hs',h,smul_dotProduct, smul_eq_mul,
    dotProduct_comm x,mul_left_comm _ (hs.eigenvalues i)]
  rcases le_or_gt c (hs.eigenvalues i) with hc | hc
  · exact mul_le_mul_of_nonneg_right hc (mul_self_nonneg _)
  · rw [hh _ hc _ ((WithLp.ofLp_eq_zero 2).ne.2
      (hs.eigenvectorBasis.orthonormal.ne_zero i)) h,zero_mul,mul_zero,mul_zero]

end Susc
end
end IsingStability.Stopped

