import CommonSite
import BlockChart
import RestrictedFlow
import InteriorSite

/-!
# Identity action on the core in Lemma 4.3(b)

The full matrix has basis labels ((c,s),w). For each pair of core labels
(c,d) the common operator acts on the entire matrix indexed by (s,w).
No dephasing of the core or either shared layer is built into this action.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S W : Type}

def sharedPart (x : Label C S × W) : Spin S × W := (x.1.2, x.2)

/-- Apply f to the shared and exterior registers and keep the core label. -/
def outsideFlip (f : (Spin S × W) ≃ (Spin S × W)) :
    (Label C S × W) ≃ (Label C S × W) :=
  let e := Equiv.prodAssoc (Spin C) (Spin S) W
  (e.trans ((Equiv.refl (Spin C)).prodCongr f)).trans e.symm

theorem outsideFlip_apply (f : (Spin S × W) ≃ (Spin S × W)) (c : Spin C) (s : Spin S) (w : W) :
    outsideFlip f ((c,s),w) = ((c,(f (s,w)).1),(f (s,w)).2) := rfl

/-- The core indices may differ. -/
def coreSector (c d : Spin C) :
    Block (Label C S × W) →ₗ[ℝ] Block (Spin S × W) where
  toFun M := Matrix.of fun i j => M ((c,i.1),i.2) ((d,j.1),j.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coreSector_apply (c d : Spin C) (M : Block (Label C S × W)) (i j : Spin S × W) :
    coreSector c d M i j = M ((c,i.1),i.2) ((d,j.1),j.2) := rfl

def coreTensor (H : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W)) :
    Block (Label C S × W) →ₗ[ℝ] Block (Label C S × W) where
  toFun M := Matrix.of fun i j => H (coreSector i.1.1 j.1.1 M) (sharedPart i) (sharedPart j)
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, map_add, Matrix.add_apply]
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply, map_smul, Matrix.smul_apply, RingHom.id_apply]

theorem coreTensor_apply (H : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W))
    (M : Block (Label C S × W)) (i j : Label C S × W) :
    coreTensor H M i j = H (coreSector i.1.1 j.1.1 M) (sharedPart i) (sharedPart j) := rfl

def coreTensorLin (C : Type) :
    (Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W)) →ₗ[ℝ]
      (Block (Label C S × W) →ₗ[ℝ] Block (Label C S × W)) where
  toFun := coreTensor
  map_add' _ _ := by ext M i j; rfl
  map_smul' _ _ := by ext M i j; rfl

theorem coreTensor_add (C : Type) (H K : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W)) :
    coreTensor (C := C) (H + K) = coreTensor H + coreTensor K :=
  map_add (coreTensorLin C) H K

theorem coreTensor_smul (C : Type) (a : ℝ) (H : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W)) :
    coreTensor (C := C) (a • H) = a • coreTensor H :=
  map_smul (coreTensorLin C) a H

theorem coreTensor_sum {I : Type} [Fintype I] (C : Type)
    (h : I → Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W)) :
    coreTensor (C := C) (∑ i, h i) = ∑ i, coreTensor (C := C) (h i) :=
  map_sum (coreTensorLin C) h Finset.univ

section Sites
variable [Fintype S] [DecidableEq S] [Fintype W]

/-- Entrywise identification on arbitrary matrices before restricting to the chart. -/
theorem coreTensor_site (C : Type) [Fintype C] [DecidableEq C]
    (f : (Spin S × W) ≃ (Spin S × W)) (spin : Spin S × W → Bool) (ω : Spin S × W → ℝ)
    (r : ℝ → ℝ) (κ : ℝ) :
    coreTensor (C := C) (siteOp f spin ω r κ) =
      siteOp (outsideFlip f) (fun x => spin (sharedPart x)) (fun x => ω (sharedPart x)) r κ := by
  ext M i j
  rfl

end Sites

variable [Fintype C] [Fintype S]

/-- Packing the two classical labels sets all off-diagonal core
sectors to zero and leaves the corresponding packed shared register on the diagonal. -/
theorem coreSector_pack (c d : Spin C) (y : Label C S → Block W) :
    coreSector c d (packBlocks y) =
      if c = d then packBlocks (fun s => y (c,s)) else 0 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases h : c = d <;> simp [coreSector_apply, packBlocks_apply, h]

/-- On the invariant label-diagonal subspace the shared generator acts
independently at each core label. -/
theorem coreTensor_pack (H : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W))
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (y : Label C S → Block W) :
    coreTensor H (packBlocks y) = packBlocks (liftCore (Spin C) (restrictedGen H) y) := by
  ext ⟨⟨c,s⟩,i⟩ ⟨⟨d,t⟩,j⟩
  rw [coreTensor_apply, coreSector_pack]
  by_cases h : c = d
  · subst d
    rw [ite_eq_left rfl, hc]
    simp [sharedPart, packBlocks_apply, liftCore, restrictedGen_apply]
  · simp [h, packBlocks_apply]

end
end IsingStability.Stopped
