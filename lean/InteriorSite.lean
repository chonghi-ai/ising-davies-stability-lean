import SiteAction
import IsingRates
import BlockChart

/-!
# Lemma 4.3(a). The one-site generator on an arbitrary exterior block

The spin and frequency at the updated site are functions of the classical
label. The exterior is untouched by the flip. The reduction is proved on
the full matrix, including every off-diagonal exterior entry.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {A C S W : Type}

section Local
variable [Fintype A] [DecidableEq A] [Fintype W]

/-- Perform a balanced site update on A, leaving the exterior W in place. -/
def insideOp (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ) :
    Block (A × W) →ₗ[ℝ] Block (A × W) :=
  siteOp (f.prodCongr (Equiv.refl W)) (fun z => spin z.1) (fun z => ω z.1) r κ

theorem inside_blocks (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ)
    (κ : ℝ) (y : A → Block W) :
    insideOp f spin ω r κ (packBlocks y) =
      packBlocks (fun x => r (ω (f x)) • y (f x) - r (ω x) • y x) := by
  apply Matrix.ext
  rintro ⟨x,u⟩ ⟨z,v⟩
  by_cases h : x = z
  · subst z
    simp [insideOp, siteOp_apply, packBlocks_apply, add_self_div_two]
  · have hf : f x ≠ f z := fun eq => h (f.injective eq)
    simp [insideOp, siteOp_apply, packBlocks_apply, h, hf]

/-- The dual local flip identity with an arbitrary exterior matrix. -/
theorem inside_flip (f : A ≃ A) (hf : Function.Involutive f) (spin : A → Bool)
    (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ) (x : A) (v : Block W) :
    insideOp f spin ω r κ (packBlocks (atom x v)) =
      packBlocks (r (ω x) • (atom (f x) v - atom x v)) := by
  rw [inside_blocks]
  congr 1
  funext z
  have he : x = f z ↔ f x = z := by
    constructor
    · rintro rfl
      exact hf z
    · rintro rfl
      exact (hf x).symm
  simp only [Pi.smul_apply, Pi.sub_apply, smul_sub, atom_apply]
  congr 1
  · by_cases h : x = f z
    · rw [ite_eq_left h, ite_eq_left (he.mp h), h]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h), smul_zero, smul_zero]
  · by_cases h : x = z
    · subst z
      rfl
    · simp [h]

end Local

abbrev Label (C S : Type) := Spin C × Spin S

def bit (i : C ⊕ S) (x : Label C S) : Bool := (splitSpin C S).symm x i

variable [DecidableEq C] [DecidableEq S]

theorem bit_write (i : C ⊕ S) (x : Label C S) (a : Bool) :
    bit i (writeSpin i x a) = a := by
  rw [bit, writeSpin_full, Function.update_self]

theorem write_same (i : C ⊕ S) (x : Label C S) : writeSpin i x (bit i x) = x := by
  apply (splitSpin C S).symm.injective
  rw [writeSpin_full, bit, Function.update_eq_self]

theorem bit_flip_twice (i : C ⊕ S) :
    Function.Involutive (fun x => writeSpin i x (!(bit i x))) := by
  intro x
  dsimp only
  rw [bit_write, Bool.not_not]
  apply (splitSpin C S).symm.injective
  rw [writeSpin_full, writeSpin_full, Function.update_idem, bit, Function.update_eq_self]

def flipAt (i : C ⊕ S) : Label C S ≃ Label C S where
  toFun x := writeSpin i x (!(bit i x))
  invFun x := writeSpin i x (!(bit i x))
  left_inv := bit_flip_twice i
  right_inv := bit_flip_twice i

theorem flipAt_involutive (i : C ⊕ S) : Function.Involutive (flipAt i) := bit_flip_twice i

/-- Convert the directed flip rate to the two possible heat-bath writes. -/
theorem flip_to_write {V : Type} [AddCommGroup V] [Module ℝ V]
    (i : C ⊕ S) (x : Label C S) (v : V) (β m : ℝ) :
    isingRate β (isingLoss (bit i x) m) • (atom (flipAt i x) v - atom x v) =
      weigh (isingProb β m) (fun a => atom (writeSpin i x a) v) - atom x v := by
  change isingRate β (isingLoss (bit i x) m) •
    (atom (writeSpin i x (!(bit i x))) v - atom x v) = _
  rw [isingRate_loss, weigh]
  have hx := write_same i x
  cases h : bit i x
  · rw [h] at hx
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hx, smul_sub, sub_smul, one_smul]
    abel
  · rw [h] at hx
    simp only [Bool.not_true, ↓reduceIte, hx, smul_sub, sub_smul, one_smul]
    abel

variable [Fintype C] [Fintype S] [Fintype W]

def interiorSite (i : C ⊕ S) (m : Label C S → ℝ) (β κ : ℝ) :
    Block (Label C S × W) →ₗ[ℝ] Block (Label C S × W) :=
  insideOp (flipAt i) (bit i) (fun x => isingLoss (bit i x) (m x)) (isingRate β) κ

/-- Lemma 4.3(a) once the local field is written in the ball chart. -/
theorem interior_updates (i : C ⊕ S) (m : Label C S → ℝ) (β κ : ℝ)
    (x : Label C S) (v : Block W) :
    interiorSite i m β κ (packBlocks (atom x v)) =
      packBlocks (weigh (isingProb β (m x)) (fun a => atom (writeSpin i x a) v) - atom x v) := by
  rw [interiorSite, inside_flip _ (flipAt_involutive i), flip_to_write]

end
end IsingStability.Stopped
