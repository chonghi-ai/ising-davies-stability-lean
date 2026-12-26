import BlockChart
import FlowTestDual
import PositiveTraceNorm

/-!
# Pinching and the full trace pairing

We keep off-diagonal entries within each exterior block. The finite-time
commutation statement uses the power series of the state generator and
trace separation, with no assumed invariant subspace for the dual.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {U W : Type} [DecidableEq U]

def blockPinch : (Block (U × W)) →ₗ[ℝ] Block (U × W) :=
  packBlocks.comp readBlocks

theorem blockPinch_apply (M : Block (U × W)) (i j : U × W) :
    blockPinch M i j = if i.1 = j.1 then M i j else 0 := by
  simp only [blockPinch, LinearMap.comp_apply, packBlocks_apply, readBlocks_apply]
  split
  next he => exact congrArg (M i) (Prod.ext he rfl)
  next => rfl

theorem blockPinch_twice (M : Block (U × W)) : blockPinch (blockPinch M) = blockPinch M := by
  simp only [blockPinch, LinearMap.comp_apply, read_pack]

theorem blockPinch_hermitian {M : Block (U × W)} (hM : M.IsHermitian) :
    (blockPinch M).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, blockPinch_apply, blockPinch_apply]
  by_cases he : i.1 = j.1
  · rw [ite_eq_left he, ite_eq_left he.symm]
    exact congrArg (fun B : Block (U × W) => B i j) hM.eq
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he), star_zero]

omit [DecidableEq U] in
theorem readBlocks_hermitian {M : Block (U × W)} (hM : M.IsHermitian) (u : U) :
    (readBlocks M u).IsHermitian := by
  ext i j
  exact congrArg (fun B : Block (U × W) => B (u,i) (u,j)) hM.eq

variable [Fintype U] [Fintype W]

theorem blockPinch_trace (M A : Block (U × W)) :
    matrixTrace _ (blockPinch M * A) = matrixTrace _ (M * blockPinch A) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, blockPinch_apply, ite_mul, mul_ite,
    zero_mul, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.1 = j.1
  · simp [h]
  · simp [h, Ne.symm h]

theorem pack_atom_test (u : U) (ρ : Block W) (A : Block (U × W)) :
    matrixTrace _ (packBlocks (atom u ρ) * A) = matrixTrace _ (ρ * readBlocks A u) := by
  rw [matrixTrace_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, packBlocks_apply, atom_apply, ite_mul,
      matrixTrace_apply, readBlocks_apply]
  · intro v _ hv
    simp [Matrix.mul_apply, packBlocks_apply, atom_apply, Ne.symm hv]

variable (H : Block (U × W) →ₗ[ℝ] Block (U × W))
    (hc : ∀ M, H (blockPinch M) = blockPinch (H M))

include hc in
omit [Fintype U] [Fintype W] in
theorem power_blockPinch (n : ℕ) (M : Block (U × W)) :
    (H ^ n) (blockPinch M) = blockPinch ((H ^ n) M) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hc]

include hc in
theorem flow_blockPinch (t : ℝ) (M : Block (U × W)) :
    EntryFlow.flow H t (blockPinch M) = blockPinch (EntryFlow.flow H t M) := by
  ext i j
  have hs := EntryFlow.hasSum H t (blockPinch M) i j
  simp only [power_blockPinch H hc, blockPinch_apply] at hs
  rw [blockPinch_apply]
  split
  next he =>
    simp only [he, ite_true] at hs
    exact hs.unique (EntryFlow.hasSum H t M i j)
  next he =>
    simp only [he, ite_false, smul_zero] at hs
    exact hs.unique hasSum_zero

include hc in
theorem flowDual_blockPinch [DecidableEq W] (hH : IsGKLS H) (t : ℝ) (A : Block (U × W)) :
    flowDual H t (blockPinch A) = blockPinch (flowDual H t A) := by
  apply flowDual_unique H hH t
  intro M
  rw [← blockPinch_trace, ← flow_blockPinch H hc, trace_flow_dual_real H hH, blockPinch_trace]

end
end IsingStability.Stopped
