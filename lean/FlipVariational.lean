import BlockVariational
import CutPinch
import DualHermitian

/-!
# Conditional differences of a ball observable

The difference of two exterior blocks is tested against the very same
state. Flipping the reference configuration reverses the difference.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq W]

def blockDiff (i : C ⊕ S) (A : Block (Label C S × W)) (η : Label C S) : Block W :=
  readBlocks A (flipAt i η) - readBlocks A η

theorem read_deltaX (i : C ⊕ S) (A : Block (Label C S × W)) (η : Label C S) :
    readBlocks (deltaX i A) η = blockDiff i A η := by
  ext u v
  rw [readBlocks_apply, deltaX, Matrix.sub_apply, siteX_conjugate]
  rfl

omit [Fintype C] [Fintype S] [Fintype W] [DecidableEq W] in
theorem blockDiff_flip (i : C ⊕ S) (A : Block (Label C S × W)) (η : Label C S) :
    blockDiff i A (flipAt i η) = -blockDiff i A η := by
  rw [blockDiff, blockDiff, flipAt_involutive i η, neg_sub]

theorem deltaX_hermitian (i : C ⊕ S) {A : Block (Label C S × W)} (hA : A.IsHermitian) :
    (deltaX i A).IsHermitian := by
  apply Matrix.IsHermitian.sub _ hA
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [Matrix.conjTranspose_apply, siteX_conjugate, siteX_conjugate]
  exact congrArg (fun B : Block (Label C S × W) => B (flipAt i x,u) (flipAt i y,v)) hA.eq

theorem deltaX_pinched (i : C ⊕ S) {A : Block (Label C S × W)} (ha : blockPinch A = A) :
    blockPinch (deltaX i A) = deltaX i A := by
  have h : deltaX i (blockPinch A) = blockPinch (deltaX i A) :=
    pauliX_pinched (flipAt i) (flipAt_involutive i) A
  rw [ha] at h
  exact h.symm

theorem xOsc_block_max (i : C ⊕ S) {A : Block (Label C S × W)} (ha : blockPinch A = A) :
    IsGreatest (Set.range fun η => ‖blockDiff i A η‖) (xOsc i A) := by
  simpa only [read_deltaX, xOsc] using pinched_norm_max _ (deltaX_pinched i ha)

theorem xOsc_pure_attains [Nonempty W] (i : C ⊕ S) {A : Block (Label C S × W)}
    (ha : blockPinch A = A) (hA : A.IsHermitian) :
    ∃ (η : Label C S) (v : W → ℂ), matrixTrace W (pureBlock v) = 1 ∧
      ‖matrixTrace W (pureBlock v * blockDiff i A η)‖ = xOsc i A := by
  obtain ⟨η, v, ht, he⟩ := pinched_norm_pure _ (deltaX_pinched i ha) (deltaX_hermitian i hA)
  rw [pack_atom_test, read_deltaX] at he
  exact ⟨η, v, ht, he⟩

theorem xOsc_pure_fixed_bit [Nonempty W] (i : C ⊕ S) {A : Block (Label C S × W)}
    (ha : blockPinch A = A) (hA : A.IsHermitian) (b : Bool) :
    ∃ (η : Label C S) (v : W → ℂ), bit i η = b ∧ matrixTrace W (pureBlock v) = 1 ∧
      ‖matrixTrace W (pureBlock v * blockDiff i A η)‖ = xOsc i A := by
  obtain ⟨η, v, ht, he⟩ := xOsc_pure_attains i ha hA
  by_cases hb : bit i η = b
  · exact ⟨η, v, hb, ht, he⟩
  · refine ⟨flipAt i η, v, ?_, ht, ?_⟩
    · change bit i (writeSpin i η (!(bit i η))) = b
      rw [bit_write]
      cases h : bit i η <;> cases b <;> simp_all
    · rw [blockDiff_flip, Matrix.mul_neg, map_neg, norm_neg, he]

end
end IsingStability.Stopped
