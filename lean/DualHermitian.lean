import FlowDualExp
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Adjoint preservation for the physical generator and both evolutions

The generator commutes with taking adjoints. Its powers and the entrywise
exponential inherit this identity. The bilinear trace pairing then gives
the same conclusion for the observable evolution at every real time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U : Type} [Fintype U] {H : Block U →ₗ[ℝ] Block U}

theorem IsGKLS.map_conjTranspose (hH : IsGKLS H) (M : Block U) :
    (H M).conjTranspose = H M.conjTranspose := by
  induction hH with
  | zero => simp
  | jump V =>
    simp only [dissipator_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      star_trivial, Matrix.mul_assoc]
    rw [add_comm]
  | ham B hB =>
    simp only [drift_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hB,
      Matrix.neg_mul, Matrix.mul_neg]
    abel
  | add _ _ ihG ihH => rw [LinearMap.add_apply, Matrix.conjTranspose_add, ihG, ihH]; rfl
  | scale _ _ ih => rw [LinearMap.smul_apply, Matrix.conjTranspose_smul, star_trivial, ih]; rfl

theorem IsGKLS.pow_conjTranspose (hH : IsGKLS H) (n : ℕ) (M : Block U) :
    ((H ^ n) M).conjTranspose = (H ^ n) M.conjTranspose := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, hH.map_conjTranspose, ih]; rfl

theorem IsGKLS.flow_conjTranspose (hH : IsGKLS H) (t : ℝ) (M : Block U) :
    (EntryFlow.flow H t M).conjTranspose = EntryFlow.flow H t M.conjTranspose := by
  apply Matrix.ext
  intro i j
  have hs := (EntryFlow.hasSum H t M j i).star
  simp only [star_smul, star_trivial, ← Matrix.conjTranspose_apply, hH.pow_conjTranspose] at hs
  exact hs.unique (EntryFlow.hasSum H t M.conjTranspose i j)

theorem matrixTrace_conjTranspose (M : Block U) :
    star (matrixTrace _ M) = matrixTrace _ M.conjTranspose := by
  simp only [matrixTrace_apply, star_sum, Matrix.conjTranspose_apply]

variable [DecidableEq U] (H : Block U →ₗ[ℝ] Block U)

theorem flowDual_conjTranspose (hH : IsGKLS H) (t : ℝ) (A : Block U) :
    (flowDual H t A).conjTranspose = flowDual H t A.conjTranspose := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply, flowDual_apply, matrixTrace_conjTranspose,
    Matrix.conjTranspose_mul, hH.flow_conjTranspose, Matrix.conjTranspose_single, star_one,
    matrixTrace_mul_comm, flowDual_apply]

theorem flowDual_hermitian (hH : IsGKLS H) (t : ℝ) (A : Block U) (hA : A.IsHermitian) :
    (flowDual H t A).IsHermitian := by
  rw [Matrix.IsHermitian, flowDual_conjTranspose H hH, hA.eq]

end
end IsingStability.Stopped
