import Lemma44

/-!
# Classical labels with a quantum exterior

For a finite classical register U and exterior basis W, a family of
exterior blocks is identified with a matrix diagonal in U. Reading the
principal blocks of an arbitrary matrix forgets only the coherences in U.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U W : Type}

/-- Insert the blocks along the classical diagonal. -/
def packBlocks [DecidableEq U] : (U → Block W) →ₗ[ℝ] Block (U × W) where
  toFun y := Matrix.of fun i j => if i.1 = j.1 then y i.1 i.2 j.2 else 0
  map_add' y z := by
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split <;> simp
  map_smul' a y := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

theorem packBlocks_apply [DecidableEq U] (y : U → Block W) (i j : U × W) :
    packBlocks y i j = if i.1 = j.1 then y i.1 i.2 j.2 else 0 := rfl

/-- Read the diagonal blocks without measuring the exterior. -/
def readBlocks : Block (U × W) →ₗ[ℝ] (U → Block W) where
  toFun M u := Matrix.of fun i j => M (u, i) (u, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readBlocks_apply (M : Block (U × W)) (u : U) (i j : W) :
    readBlocks M u i j = M (u, i) (u, j) := rfl

theorem read_pack [DecidableEq U] (y : U → Block W) : readBlocks (packBlocks y) = y := by
  funext u
  ext i j
  simp [readBlocks_apply, packBlocks_apply]

variable [Fintype U] [Fintype W]

theorem read_trace (M : Block (U × W)) :
    (∑ u, matrixTrace W (readBlocks M u)) = matrixTrace (U × W) M := by
  rw [matrixTrace_apply, Fintype.sum_prod_type]
  rfl

theorem pack_trace [DecidableEq U] (y : U → Block W) :
    matrixTrace (U × W) (packBlocks y) = ∑ u, matrixTrace W (y u) := by
  rw [← read_trace, read_pack]

/-- A compression onto any single classical label is positive. -/
theorem read_psd {M : Block (U × W)} (hm : psd M) (u : U) : psd (readBlocks M u) := by
  constructor
  · ext i j
    exact congrArg (fun N : Block (U × W) => N (u, i) (u, j)) hm.1
  · classical
    intro v
    have h := hm.2 (fun i => if u = i.1 then v i.2 else 0)
    simpa [Fintype.sum_prod_type, apply_ite star, ite_mul, mul_ite, readBlocks_apply] using h

/-- The quadratic form of the packed matrix is the sum of the block forms. -/
theorem pack_psd [DecidableEq U] {y : U → Block W} (hy : ∀ u, psd (y u)) :
    psd (packBlocks y) := by
  constructor
  · ext i j
    rw [Matrix.conjTranspose_apply, packBlocks_apply, packBlocks_apply]
    by_cases h : i.1 = j.1
    · rw [ite_eq_left h, ite_eq_left h.symm, ← h]
      exact congrArg (fun N : Block W => N i.2 j.2) (hy i.1).1
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  · intro v
    simp only [Fintype.sum_prod_type, packBlocks_apply, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun u _ => ?_
    simpa [Finset.sum_ite_eq] using (hy u).2 (fun i => v (u, i))

end
end IsingStability.Stopped
