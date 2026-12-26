import Lemma44
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite direct sums of full matrix algebras with identity on the interior. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Sectors34
noncomputable section

variable {Y W X S : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] (g : Y → W) (e : S ≃ Y × X)

abbrev Fiber (w : W) := {y // g y = w}
abbrev Pieces := (w : W) → Block (Fiber g w)

def assemble : Pieces g →⋆ₐ[ℂ] Block Y := by
  let a := (Equiv.sigmaFiberEquiv g).symm
  let r : Pieces g →+* Block Y := {
    toFun B := (Matrix.blockDiagonal' B).submatrix a a
    map_one' := by rw [Matrix.blockDiagonal'_one,Matrix.submatrix_one_equiv]
    map_zero' := by rw [Matrix.blockDiagonal'_zero]; rfl
    map_mul' B C := by
      change (Matrix.blockDiagonal' (fun w => B w * C w)).submatrix a a = _
      rw [Matrix.blockDiagonal'_mul,Matrix.submatrix_mul_equiv]
    map_add' B C := by rw [Matrix.blockDiagonal'_add];rfl }
  refine ⟨AlgHom.mk' r ?_,?_⟩
  · intro z B
    change (Matrix.blockDiagonal' (z • B)).submatrix a a = _
    rw [Matrix.blockDiagonal'_smul]
    rfl
  · intro B
    change (Matrix.blockDiagonal' (fun w => (B w).conjTranspose)).submatrix a a =
      ((Matrix.blockDiagonal' B).submatrix a a).conjTranspose
    rw [Matrix.conjTranspose_submatrix,Matrix.blockDiagonal'_conjTranspose]

theorem assemble_injective : Function.Injective (assemble g) :=
  (Matrix.submatrix_injective (Equiv.sigmaFiberEquiv g).symm.surjective
    (Equiv.sigmaFiberEquiv g).symm.surjective).comp Matrix.blockDiagonal'_injective

theorem assemble_off (B : Pieces g) {i j : Y} (h : g i ≠ g j) : assemble g B i j = 0 :=
  Matrix.blockDiagonal'_apply_ne B ⟨i,rfl⟩ ⟨j,rfl⟩ h

theorem assemble_on (B : Pieces g) {i j : Y} (h : g i = g j) :
    assemble g B i j = B (g i) ⟨i,rfl⟩ ⟨j,h.symm⟩ := by
  change Matrix.blockDiagonal' B ((Equiv.sigmaFiberEquiv g).symm i)
    ((Equiv.sigmaFiberEquiv g).symm j) = _
  rw [show (Equiv.sigmaFiberEquiv g).symm j = ⟨g i,⟨j,h.symm⟩⟩ from
    (Equiv.symm_apply_eq _).mpr rfl]
  exact Matrix.blockDiagonal'_apply_eq B _ _ _

def amplify : Block Y →⋆ₐ[ℂ] Block S := by
  let r : Block Y →+* Block S := {
    toFun B := (Matrix.blockDiagonal (fun _ : X => B)).submatrix e e
    map_one' := by
      change (Matrix.blockDiagonal (1 : X → Block Y)).submatrix e e = _
      rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]
    map_zero' := by
      change (Matrix.blockDiagonal (0 : X → Block Y)).submatrix e e = _
      rw [Matrix.blockDiagonal_zero];rfl
    map_mul' B C := by rw [Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]
    map_add' B C := by
      change (Matrix.blockDiagonal ((fun _ : X => B)+(fun _ => C))).submatrix e e = _
      rw [Matrix.blockDiagonal_add]; rfl }
  refine ⟨AlgHom.mk' r ?_,?_⟩
  · intro z B
    change (Matrix.blockDiagonal (z • (fun _ : X => B))).submatrix e e = _
    rw [Matrix.blockDiagonal_smul];rfl
  · intro B
    change (Matrix.blockDiagonal (fun _ : X => B.conjTranspose)).submatrix e e =
      ((Matrix.blockDiagonal (fun _ : X => B)).submatrix e e).conjTranspose
    rw [Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]

theorem amplify_apply (B : Block Y) (a b : S) :
    amplify e B a b = if (e a).2 = (e b).2 then B (e a).1 (e b).1 else 0 := rfl

theorem amplify_injective [Nonempty X] : Function.Injective (amplify e) := by
  intro B C h
  obtain ⟨x⟩ := ‹Nonempty X›
  ext i j
  simpa only [amplify_apply,Equiv.apply_symm_apply,ite_true] using
    congrArg (fun M : Block S => M (e.symm (i,x)) (e.symm (j,x))) h

def represent := (amplify e).comp (assemble g)

theorem represent_apply (B : Pieces g) (a b : S) :
    represent g e B a b = if (e a).2 = (e b).2 then
      assemble g B (e a).1 (e b).1 else 0 := rfl

def algebra := (represent g e).range

def iso [Nonempty X] : Pieces g ≃⋆ₐ[ℂ] ↥(algebra g e) :=
  StarAlgEquiv.ofInjective (represent g e) ((amplify_injective e).comp (assemble_injective g))

def pairs : (Σ w, Fiber g w × Fiber g w) ≃ {p : Y × Y // g p.1 = g p.2} where
  toFun q := ⟨(q.2.1.val,q.2.2.val),q.2.1.property.trans q.2.2.property.symm⟩
  invFun p := ⟨g p.val.1,⟨p.val.1,rfl⟩,⟨p.val.2,p.property.symm⟩⟩
  left_inv := by rintro ⟨_,⟨i,rfl⟩,⟨j,h⟩⟩; rfl
  right_inv := by intro p; rfl

theorem dimension [Nonempty X] :
    Module.finrank ℂ ↥(algebra g e) = Fintype.card {p : Y × Y // g p.1 = g p.2} := by
  let a : Pieces g ≃ₗ[ℂ] ↥(algebra g e) := (iso g e).toAlgEquiv.toLinearEquiv
  rw [← a.finrank_eq,← Fintype.card_congr (pairs g),Fintype.card_sigma]
  unfold Pieces
  rw [Module.finrank_pi_fintype]
  simp only [Block,Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_prod]

theorem squares [Nonempty X] :
    Module.finrank ℂ ↥(algebra g e) = ∑ w, (Fintype.card (Fiber g w))^2 := by
  rw [dimension,← Fintype.card_congr (pairs g),Fintype.card_sigma]
  simp only [Fintype.card_prod,sq]

end
end IsingStability.Stopped.Sectors34
