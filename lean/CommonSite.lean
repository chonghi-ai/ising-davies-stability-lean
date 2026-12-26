import SiteAction

/-!
# Shared-site conjugations and exterior terms in Lemma 4.3(b)

On the shared register, conjugation by a Pauli Z changes the sign precisely
between labels with different bits at that site. Exterior maps act on every
matrix block, including blocks between distinct shared labels. We use only
real linearity for this blockwise extension and the covariance identities.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {S W : Type}

/-- Conjugation by Z at site l of the shared register. -/
def zConj (l : S) : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W) where
  toFun M := Matrix.of fun i j => if i.1 l = j.1 l then M i j else -M i j
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> abel
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp only [smul_neg]

theorem zConj_apply (l : S) (M : Block (Spin S × W)) (i j : Spin S × W) :
    zConj l M i j = if i.1 l = j.1 l then M i j else -M i j := rfl

/-- Extract a two-sided block without setting its two labels equal. -/
def exteriorSector (s t : Spin S) : Block (Spin S × W) →ₗ[ℝ] Block W where
  toFun M := Matrix.of fun i j => M (s, i) (t, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exteriorSector_apply (s t : Spin S) (M : Block (Spin S × W)) (i j : W) :
    exteriorSector s t M i j = M (s, i) (t, j) := rfl

/-- Apply K independently to each shared-register block. -/
def onExterior (K : Block W →ₗ[ℝ] Block W) :
    Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W) where
  toFun M := Matrix.of fun i j => K (exteriorSector i.1 j.1 M) i.2 j.2
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, map_add, Matrix.add_apply]
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply, map_smul, Matrix.smul_apply, RingHom.id_apply]

theorem onExterior_apply (K : Block W →ₗ[ℝ] Block W) (M : Block (Spin S × W))
    (i j : Spin S × W) :
    onExterior K M i j = K (exteriorSector i.1 j.1 M) i.2 j.2 := rfl

theorem exteriorSector_z (s t : Spin S) (l : S) (M : Block (Spin S × W)) :
    exteriorSector s t (zConj l M) =
      if s l = t l then exteriorSector s t M else -exteriorSector s t M := by
  ext i j
  split <;> simp_all only [exteriorSector_apply, zConj_apply, Matrix.neg_apply, ↓reduceIte]

theorem exterior_z (K : Block W →ₗ[ℝ] Block W) (l : S) (M : Block (Spin S × W)) :
    onExterior K (zConj l M) = zConj l (onExterior K M) := by
  ext i j
  rw [onExterior_apply, exteriorSector_z, zConj_apply, onExterior_apply]
  split <;> simp only [map_neg, Matrix.neg_apply]

variable [Fintype S] [DecidableEq S] [Fintype W]

theorem exterior_trace (K : Block W →ₗ[ℝ] Block W)
    (ht : ∀ M, matrixTrace W (K M) = 0) (M : Block (Spin S × W)) :
    matrixTrace _ (onExterior K M) = 0 := by
  rw [matrixTrace_apply, Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun s _ => ht (exteriorSector s s M)

/-- A simultaneous flip preserves agreement at every shared site. This
agreement test is the only property of the permutation used here. -/
theorem siteOp_z (f : (Spin S × W) ≃ (Spin S × W)) (spin : Spin S × W → Bool)
    (ω : Spin S × W → ℝ) (r : ℝ → ℝ) (κ : ℝ) (l : S)
    (hf : ∀ i j, (f i).1 l = (f j).1 l ↔ i.1 l = j.1 l) (M : Block (Spin S × W)) :
    siteOp f spin ω r κ (zConj l M) = zConj l (siteOp f spin ω r κ M) := by
  ext i j
  simp only [siteOp_apply, zConj_apply, hf i j]
  by_cases h : i.1 l = j.1 l
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, smul_neg]
    split <;> abel

end
end IsingStability.Stopped
