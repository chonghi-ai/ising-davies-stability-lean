import ZeroBathBoundNorm

/-! # Trace norm duality and convex residual estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V W : Type} [DecidableEq W] (p : V → W) (s : Finset W)

open scoped Matrix.Norms.L2Operator

theorem zeroBath_recip (m : ℕ) (hm : 0 < m) : (m:ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (show (1:ℝ) ≤ (m:ℝ) by exact_mod_cast hm)

variable [Fintype V] [DecidableEq V]

theorem zeroBathRemainder_trace_bound (hs : 0 < s.card) (hp : ∀ x, p x ∈ s) (M : Block V) :
    traceNorm (zeroBathRemainder p s M) ≤ (1-(s.card:ℝ)⁻¹) * traceNorm M := by
  apply traceNorm_le
  intro A ha
  rw [zeroBathRemainder_pair]
  refine (traceNorm_test_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg _))
  exact (zeroBathRemainder_norm p s hp A).trans (mul_le_of_le_one_right
    (sub_nonneg.mpr (zeroBath_recip _ hs)) ha)

theorem zeroBath_finite_estimate (m : ℕ) (hm : 0 < m)
    (M P F : Block V) (hP : traceNorm (P - (m:ℝ)⁻¹ • M) ≤ (1-(m:ℝ)⁻¹) * traceNorm M)
    (hF : traceNorm F ≤ traceNorm M) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    traceNorm (a • (M - ((1-a/2) • P + (a/2) • F))) ≤
      (2*a - (2*a-a^2)/m) * traceNorm M := by
  let z := (m:ℝ)⁻¹
  have hb : 0 ≤ 1 - a/2 := by linarith
  have hd : 0 ≤ 1 - (1-a/2)*z := sub_nonneg.mpr
    ((mul_le_of_le_one_right hb (zeroBath_recip m hm)).trans (by linarith))
  rw [show M - ((1-a/2) • P + (a/2) • F) =
    ((1-(1-a/2)*z) • M - (1-a/2) • (P-z • M)) - (a/2) • F by module,
    traceNorm_smul,abs_of_nonneg ha]
  have h1 := traceNorm_sub_le ((1-(1-a/2)*z) • M) ((1-a/2) • (P-z • M))
  rw [traceNorm_smul,traceNorm_smul,abs_of_nonneg hd,abs_of_nonneg hb] at h1
  have h2 := traceNorm_smul (a/2) F
  rw [abs_of_nonneg (by positivity : 0 ≤ a/2)] at h2
  have h3 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP hb))
  have h4 := h2.trans_le (mul_le_mul_of_nonneg_left hF (by positivity))
  refine (mul_le_mul_of_nonneg_left ((traceNorm_sub_le _ _).trans (add_le_add h3 h4)) ha).trans_eq ?_
  unfold z
  ring

end
end IsingStability.Stopped
