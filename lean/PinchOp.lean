import BlockChart
import PauliDavies
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Contraction of dephasing in the classical register

Separate one classical label at a time by averaging with a diagonal
sign conjugation. The norm here is the operator norm on Euclidean space.
No dimension factor or trace normalization occurs.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {U W : Type} [DecidableEq U]

/-- Keep each block indexed by s and the single remaining complementary block. -/
def pinchOn (s : Finset U) (A : Block (U × W)) : Block (U × W) :=
  Matrix.of fun i j =>
    if i.1 = j.1 ∨ (i.1 ∉ s ∧ j.1 ∉ s) then A i j else 0

theorem pinchOn_empty (A : Block (U × W)) : pinchOn ∅ A = A := by
  ext i j
  simp [pinchOn]

variable [Fintype U]

theorem pinchOn_univ (A : Block (U × W)) :
    pinchOn Finset.univ A = packBlocks (readBlocks A) := by
  ext ⟨i,v⟩ ⟨j,w⟩
  by_cases h : i = j
  · subst j
    simp [pinchOn, packBlocks_apply, readBlocks_apply]
  · simp [pinchOn, packBlocks_apply, h]

variable [Fintype W] [DecidableEq W]

def blockSign (u : U) : Block (U × W) :=
  Matrix.diagonal fun i => if i.1 = u then -1 else 1

theorem blockSign_norm_le (u : U) : ‖blockSign (W := W) u‖ ≤ 1 := by
  rw [blockSign, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  by_cases hi : i.1 = u <;> simp [hi]

/-- Splitting off a single label cancels precisely its off-block entries. -/
theorem pinchOn_insert (u : U) (s : Finset U) (A : Block (U × W)) :
    (2 : ℂ) • pinchOn (insert u s) A =
      pinchOn s A + blockSign u * pinchOn s A * blockSign u := by
  rw [two_smul]
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [Matrix.add_apply, blockSign, Matrix.mul_diagonal, Matrix.diagonal_mul,
    pinchOn, Matrix.of_apply, Finset.mem_insert]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = u <;> simp [hi]
  by_cases hi : i = u
  · subst i
    simp [hij, Ne.symm hij]
    split <;> simp
  by_cases hj : j = u
  · subst j
    simp [hi]
  simp [hij, hi, hj]

theorem pinchOn_norm_le (s : Finset U) (A : Block (U × W)) :
    ‖pinchOn s A‖ ≤ ‖A‖ := by
  induction s using Finset.induction_on with
  | empty => rw [pinchOn_empty]
  | @insert u s _ ih =>
    let B := pinchOn s A
    let D := blockSign (W := W) u
    have hd : ‖D‖ ≤ 1 := blockSign_norm_le u
    have hb : ‖D * B * D‖ ≤ ‖B‖ := by
      calc
        _ ≤ ‖D * B‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖D * B‖ := mul_le_of_le_one_right (norm_nonneg _) hd
        _ ≤ ‖D‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) hd
    refine (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp ?_
    calc
      2 * ‖pinchOn (insert u s) A‖ = ‖(2:ℂ) • pinchOn (insert u s) A‖ := by
        rw [norm_smul, Complex.norm_two]
      _ = ‖B + D * B * D‖ := by rw [pinchOn_insert]
      _ ≤ ‖B‖ + ‖D * B * D‖ := norm_add_le _ _
      _ ≤ ‖A‖ + ‖A‖ := add_le_add ih (hb.trans ih)
      _ = 2 * ‖A‖ := (two_mul _).symm

/-- Dephasing is contractive even for a non-Hermitian observable. -/
theorem pack_read_norm_le (A : Block (U × W)) : ‖packBlocks (readBlocks A)‖ ≤ ‖A‖ := by
  rw [← pinchOn_univ]
  exact pinchOn_norm_le _ _

/-- A flip permutes whole classical blocks. It therefore commutes
with pinching, as does the difference used in the X oscillation. -/
theorem pauliX_pinched (f : U ≃ U) (hf : Function.Involutive f) (A : Block (U × W)) :
    let X := pauliX (f.prodCongr (Equiv.refl W))
    X * packBlocks (readBlocks A) * X - packBlocks (readBlocks A) =
      packBlocks (readBlocks (X * A * X - A)) := by
  intro X
  let p := f.prodCongr (Equiv.refl W)
  have hp : Function.Involutive p := by
    rintro ⟨i,v⟩
    change (f (f i), v) = (i,v)
    rw [hf i]
  have hx (B : Block (U × W)) (i j : U × W) :
      (X * B * X) i j = B (p i) (p j) := by
    simpa only [one_mul, mul_one] using! rowFlip_sandwich p hp (fun _ => 1) B i j
  ext ⟨i,v⟩ ⟨j,w⟩
  simp only [Matrix.sub_apply, hx, packBlocks_apply, readBlocks_apply, p,
    Equiv.prodCongr_apply]
  by_cases he : i = j
  · subst j
    simp
  · simp [he]

/-- Pinching cannot increase the X oscillation at a classical label flip. -/
theorem pauliX_pinched_norm_le (f : U ≃ U) (hf : Function.Involutive f) (A : Block (U × W)) :
    let X := pauliX (f.prodCongr (Equiv.refl W))
    ‖X * packBlocks (readBlocks A) * X - packBlocks (readBlocks A)‖ ≤ ‖X * A * X - A‖ := by
  intro X
  exact (congrArg norm (pauliX_pinched f hf A)).le.trans (pack_read_norm_le _)

end
end IsingStability.Stopped
