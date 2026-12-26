import RecheckVolume

/-! # Equality in the expectation estimate for an arbitrary contraction -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {V W : Type} [Fintype V]

def mass (v : V → ℂ) := (matrixTrace V (pureBlock v)).re
def test (H : Block V) (v : V → ℂ) := (matrixTrace V (pureBlock v * H)).re

theorem mass_norm (v : V → ℂ) : mass v = ‖toLp 2 v‖^2 := by
  have h : matrixTrace V (pureBlock v) = (↑‖toLp 2 v‖ : ℂ)^2 := by
    change dotProduct (toLp 2 v).ofLp (star (toLp 2 v).ofLp) = _
    rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    rfl
  rw [mass,h,← Complex.ofReal_pow,Complex.ofReal_re]

theorem test_neg (H : Block V) (v : V → ℂ) : test (-H) v = -test H v := by
  simp only [test, mul_neg,map_neg,Complex.neg_re]

variable [DecidableEq V]

theorem test_le {H : Block V} (hh : ‖H‖ ≤ 1) (v : V → ℂ) :
    test H v ≤ mass v :=
  (Complex.re_le_norm _).trans ((psd_trace_mul_bound _ H (pureBlock_psd v)).trans
    (mul_le_of_le_one_right (psd_trace_nonneg (pureBlock_psd v)) hh))

theorem test_eq {H : Block V} (hh : ‖H‖ ≤ 1) {v : V → ℂ}
    (he : test H v = mass v) : H.mulVec v = v := by
  have h := (Matrix.l2_opNorm_mulVec H v).trans (mul_le_of_le_one_left (norm_nonneg _) hh)
  have hs : ‖toLp 2 v - toLp 2 (H.mulVec v)‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),EuclideanSpace.inner_eq_star_dotProduct]
    rw [test,pureBlock_expectation,mass_norm] at he
    change ‖toLp 2 v‖ ^ 2 - 2 * (dotProduct (H.mulVec v) (star v)).re +
      ‖toLp 2 (H.mulVec v)‖^2 = 0
    have hl := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr h
    have hn := sq_nonneg ‖toLp 2 v - toLp 2 (H.mulVec v)‖
    rw [norm_sub_sq (𝕜 := ℂ),EuclideanSpace.inner_eq_star_dotProduct] at hn
    change 0 ≤ ‖toLp 2 v‖ ^ 2 - 2 * (dotProduct (H.mulVec v) (star v)).re +
      ‖toLp 2 (H.mulVec v)‖^2 at hn
    linarith only [hn,hl,he]
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
  exact congrArg ofLp hz.symm

theorem sat_neg {H : Block V} (hh : ‖H‖ ≤ 1) (s : Finset W) (r : W → V → ℂ)
    (he : (∑ i ∈ s, test (-H) (r i)) = ∑ i ∈ s, mass (r i)) :
    ∀ i ∈ s, H.mulVec (r i) = -r i := by
  have h : ‖-H‖ ≤ 1 := by rwa [norm_neg]
  intro i hi
  have ht := (Finset.sum_eq_sum_iff_of_le (s := s)
    (fun j _ => test_le h (r j))).mp he i hi
  have hu := test_eq h ht
  rwa [Matrix.neg_mulVec,neg_eq_iff_eq_neg] at hu

theorem pos_test [Nonempty V] (M : Block V) (hm : M.IsHermitian) :
    ∃ v : V → ℂ, mass v = 1 ∧ (test M v = ‖M‖ ∨ test M v = -‖M‖) := by
  let r := fun i => (hm.eigenvalues i : ℂ)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖r j‖) Finset.univ_nonempty
  have h : ‖r i‖ = ‖M‖ := by
    rw [hermitian_norm_eigenvalues M hm]
    exact le_antisymm (norm_le_pi_norm r i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ j))
  refine ⟨hm.eigenvectorBasis i,?_,?_⟩
  · rw [mass,pureBlock_eigen_trace M hm i,Complex.one_re]
  rw [test,pureBlock_eigen_expectation M hm i,Complex.ofReal_re,← h]
  unfold r
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 0 (hm.eigenvalues i) with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_nonpos h,neg_neg])

end Triangle
end
end IsingStability.Stopped
