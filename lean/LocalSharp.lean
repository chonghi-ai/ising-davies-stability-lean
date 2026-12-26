import Lemma32
import PauliSharp

/-!
# Lemma 3.2 has optimal constant on every nonempty support

The difference of flip conjugation and the identity annihilates the
identity. Its extension by spectators has norm two, attained on the
same Pauli Z witnessing sharpness of the averaging bound.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (i : V)

def xDifference (i : V) : Block (Spin V) →ₗ[ℂ] Block (Spin V) where
  toFun O := spinAd i false O - O
  map_add' A B := by rw [map_add]; abel
  map_smul' c O := by
    ext σ τ
    rw [Matrix.sub_apply, spinAd_X_apply, Matrix.smul_apply, Matrix.smul_apply,
      RingHom.id_apply, Matrix.smul_apply, Matrix.sub_apply, spinAd_X_apply, smul_sub]

theorem xDifference_apply (O : Block (Spin V)) :
    xDifference i O = spinAd i false O - O := rfl

theorem xDifference_one : xDifference i 1 = 0 := by
  rw [xDifference_apply, sub_eq_zero]
  ext σ τ
  simp [spinAd_X_apply, Matrix.one_apply]

theorem xDifference_attains :
    ‖xDifference i (spinZ i)‖ = 2 := by
  rw [xDifference_apply, spinZ_X, ite_eq_left rfl,
    show -spinZ i - spinZ i = -((2:ℝ) • spinZ i) by module, norm_neg, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), spinZ_norm, mul_one]

theorem xDifference_norm : inducedNorm ((xDifference i).restrictScalars ℝ) = 2 := by
  apply le_antisymm
  · refine inducedNorm_le _ _ (by norm_num) fun O => ?_
    change ‖spinAd i false O - O‖ ≤ _
    exact (norm_sub_le _ _).trans (by rw [spinAd_norm, two_mul])
  · have h := inducedNorm_bound ((xDifference i).restrictScalars ℝ) (spinZ i)
    rw [LinearMap.restrictScalars_apply, xDifference_attains, spinZ_norm, mul_one] at h
    exact h

variable (P : V → Prop) [DecidablePred P] (hi : P i)

theorem onSupport_xDifference :
    onSupport P ((xDifference (⟨i,hi⟩ : {j // P j})).restrictScalars ℝ) =
      (xDifference i).restrictScalars ℝ := by
  apply LinearMap.ext
  intro O
  apply (relabelBlock (supportSplit P)).injective
  ext ⟨s,a⟩ ⟨t,b⟩
  have h := onSupport_sector P ((xDifference (⟨i,hi⟩ : {j // P j})).restrictScalars ℝ) O s t
  refine (congrArg (fun M => M a b) h).trans ?_
  rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, xDifference_apply,
    xDifference_apply, relabelBlock_apply, Matrix.sub_apply, Matrix.sub_apply,
    spinAd_X_apply, spinAd_X_apply, exteriorSector_apply, exteriorSector_apply,
    relabelBlock_apply, relabelBlock_apply, split_flip_inside_symm P i hi,
    split_flip_inside_symm P i hi]

include hi in
theorem local_map_sharp_hermitian (c : ℝ) :
    (∀ G : Block (Spin {j // P j}) →ₗ[ℂ] Block (Spin {j // P j}), G 1 = 0 →
      ∀ O : Block (Spin V), O.IsHermitian → ‖onSupport P (G.restrictScalars ℝ) O‖ ≤
        c * inducedNorm (onSupport P (G.restrictScalars ℝ)) *
          ∑ k ∈ Finset.univ.filter P, fullQ k O) ↔ 1/2 ≤ c := by
  constructor
  · intro hc
    have h := hc (xDifference (⟨i,hi⟩ : {j // P j})) (xDifference_one _)
      (spinZ i) (spinZ_hermitian i)
    rw [onSupport_xDifference, xDifference_norm, LinearMap.restrictScalars_apply,
      xDifference_attains, (spinZ_extremizer i P hi).2] at h
    linarith
  · intro hc G hg O _
    refine (local_map_bound P G hg O).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (inducedNorm_nonneg _))
      (Finset.sum_nonneg fun k _ => fullQ_nonneg k O)

include hi in
theorem local_map_sharp (c : ℝ) :
    (∀ G : Block (Spin {j // P j}) →ₗ[ℂ] Block (Spin {j // P j}), G 1 = 0 →
      ∀ O : Block (Spin V), ‖onSupport P (G.restrictScalars ℝ) O‖ ≤
        c * inducedNorm (onSupport P (G.restrictScalars ℝ)) *
          ∑ k ∈ Finset.univ.filter P, fullQ k O) ↔ 1/2 ≤ c := by
  constructor
  · exact fun h => (local_map_sharp_hermitian i P hi c).mp fun G hg O _ => h G hg O
  · intro hc G hg O
    refine (local_map_bound P G hg O).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (inducedNorm_nonneg _))
      (Finset.sum_nonneg fun k _ => fullQ_nonneg k O)

end
end IsingStability.Stopped
