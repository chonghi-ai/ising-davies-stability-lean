import PauliDavies
import InteriorSite
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A one-spin equality case for (4.10)

With a one-dimensional exterior of mass one, the two classical atoms
evaluate Pauli Z at opposite eigenvalues. Conjugating Z by the only
available spin flip reverses its sign.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator

def sharpSite : Unit ⊕ Empty := .inl ()
def sharpPlus : Label Unit Empty := (fun _ => true, fun _ => false)
def sharpMinus : Label Unit Empty := (fun _ => false, fun _ => false)
def sharpRho : Block Unit := 1

def sharpZ : Block (Label Unit Empty × Unit) := pauliZ (fun z => bit sharpSite z.1)
def sharpX : Block (Label Unit Empty × Unit) :=
  pauliX ((flipAt sharpSite).prodCongr (Equiv.refl Unit))

theorem sharp_flip : flipAt sharpSite sharpPlus = sharpMinus := by
  apply Prod.ext
  · funext i
    cases i
    rfl
  · rfl

theorem sharp_psd : psd sharpRho := by
  refine ⟨by simp [sharpRho], fun v => ?_⟩
  rw [Fintype.sum_unique, Fintype.sum_unique]
  simp [sharpRho, Complex.mul_re, sub_eq_add_neg]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem sharp_mass : (matrixTrace _ sharpRho).re = 1 := by
  rw [matrixTrace_apply, Fintype.sum_unique]
  simp [sharpRho]

theorem sharp_atom_Z (x : Label Unit Empty) :
    matrixTrace _ (packBlocks (atom x sharpRho) * sharpZ) =
      if bit sharpSite x then 1 else -1 := by
  rw [sharpZ, pauliZ, matrixTrace_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Fintype.sum_unique]
    simp [Matrix.mul_diagonal, packBlocks_apply, atom_apply, sharpRho]
  · intro y _ h
    simp [Matrix.mul_diagonal, packBlocks_apply, atom_apply, Ne.symm h]

theorem sharp_expectation :
    ‖matrixTrace _ ((packBlocks (atom sharpPlus sharpRho) -
      packBlocks (atom sharpMinus sharpRho)) * sharpZ)‖ = 2 := by
  rw [sub_mul, map_sub, sharp_atom_Z, sharp_atom_Z,
    show bit sharpSite sharpPlus = true from rfl,
    show bit sharpSite sharpMinus = false from rfl]
  norm_num

theorem sharp_Z_norm : ‖sharpZ‖ = 1 := by
  rw [sharpZ, pauliZ, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun z => ?_
    cases bit sharpSite z.1 <;> simp
  · refine le_trans ?_ (norm_le_pi_norm _ (sharpPlus, ()))
    simp [show bit sharpSite sharpPlus = true from rfl]

theorem sharp_XZX : sharpX * sharpZ * sharpX = -sharpZ := by
  let f := (flipAt sharpSite).prodCongr (Equiv.refl Unit)
  have hf : Function.Involutive f := by
    rintro ⟨x,u⟩
    exact Prod.ext (flipAt_involutive sharpSite x) rfl
  have hspin (i : Label Unit Empty × Unit) :
      bit sharpSite (f i).1 = !(bit sharpSite i.1) :=
    bit_write sharpSite i.1 _
  ext i j
  rw [sharpX, pauliX, rowFlip_sandwich f hf, one_mul, mul_one, Matrix.neg_apply,
    sharpZ, pauliZ, Matrix.diagonal_apply, Matrix.diagonal_apply, hspin]
  simp only [f.injective.eq_iff]
  by_cases hij : i = j <;> cases bit sharpSite i.1 <;> simp [hij]

theorem sharp_variation : ‖sharpX * sharpZ * sharpX - sharpZ‖ = 2 := by
  rw [sharp_XZX, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℂ sharpZ, norm_smul,
    Complex.norm_two, sharp_Z_norm, mul_one]

end
end IsingStability.Stopped
