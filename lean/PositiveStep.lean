import GKLS
import Sandwich

/-!
# A positive perturbation of a finite GKLS generator

A fixed quadratic correction and a scalar shift give a positive map for
each positive step size. The correction is independent of the step size.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A]

private def stepCorrection (T : Block A) : Block A →ₗ[ℝ] Block A where
  toFun M := T * M * T.conjTranspose
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

variable [DecidableEq A]

private theorem psd_step_aux (T : Block A) {ε : ℝ} (hε : 0 < ε)
    {M : Block A} (hm : psd M) :
    psd (T * M + M * T.conjTranspose + ε • stepCorrection T M + (1 / ε) • M) := by
  have cancel (X : Block A) : (1 / ε) • ε • X = X := by
    rw [smul_smul, one_div_mul_cancel hε.ne', one_smul]
  have heq : T * M + M * T.conjTranspose + ε • stepCorrection T M + (1 / ε) • M =
      (1 / ε) • ((1 + ε • T) * M * (1 + ε • T).conjTranspose) := by
    change T * M + M * T.conjTranspose + ε • (T * M * T.conjTranspose) + (1 / ε) • M = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, cancel]
    abel
  rw [heq]
  exact psd_smul (div_nonneg zero_le_one hε.le) (psd_sandwich _ hm)

/-- Uniform correction for all positive scales and all positive input blocks. -/
theorem IsGKLS.positiveStep {H : Block A →ₗ[ℝ] Block A} (h : IsGKLS H) :
    ∃ (B : Block A →ₗ[ℝ] Block A) (c : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ M, psd M → psd (H M + ε • B M + (c / ε) • M) := by
  induction h with
  | zero =>
    refine ⟨0, 0, fun ε _ M _ => ?_⟩
    simpa only [LinearMap.zero_apply, zero_div, zero_smul, smul_zero, add_zero] using
      (psd_zero (W := A))
  | jump V =>
    let T := (-(1 / 2) : ℝ) • (V.conjTranspose * V)
    refine ⟨stepCorrection T, 1, fun ε hε M hm => ?_⟩
    have heq : dissipator V M + ε • stepCorrection T M + (1 / ε) • M =
        V * M * V.conjTranspose +
        (T * M + M * T.conjTranspose + ε • stepCorrection T M + (1 / ε) • M) := by
      have hT : T.conjTranspose = T := by
        unfold T
        rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [hT, dissipator_apply]
      unfold T
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_add]
      simp only [neg_smul]
      abel
    rw [heq]
    exact psd_add (psd_sandwich V hm) (psd_step_aux T hε hm)
  | ham T hT =>
    refine ⟨stepCorrection T, 1, fun ε hε M hm => ?_⟩
    simpa only [drift_apply, hT, Matrix.mul_neg, sub_eq_add_neg] using
      psd_step_aux T hε hm
  | @add G H _ _ ihG ihH =>
    obtain ⟨B, c, hB⟩ := ihG
    obtain ⟨D, d, hD⟩ := ihH
    refine ⟨B + D, c + d, fun ε hε M hm => ?_⟩
    have heq : (G + H) M + ε • (B + D) M + ((c + d) / ε) • M =
        (G M + ε • B M + (c / ε) • M) + (H M + ε • D M + (d / ε) • M) := by
      simp only [LinearMap.add_apply, smul_add, add_div, add_smul]
      abel
    rw [heq]
    exact psd_add (hB ε hε M hm) (hD ε hε M hm)
  | @scale r H hr _ ih =>
    obtain ⟨B, c, hB⟩ := ih
    refine ⟨r • B, r*c, fun ε hε M hm => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_comm ε r, mul_div_assoc,
      ← smul_smul r, ← smul_add, ← smul_add]
    exact psd_smul hr (hB ε hε M hm)

end
end IsingStability.Stopped
