import InteriorSite
import PauliDavies
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The observable tested by a single flipped classical label

The exterior need not be diagonal. The trace pairing is complex bilinear.
The norm used for a local oscillation is the Euclidean operator norm.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

section Linear
variable {U W I : Type} [Fintype U] [Fintype W] [DecidableEq U]

def cqTest (A : Block (U × W)) : (U → Block W) →ₗ[ℝ] ℂ where
  toFun y := matrixTrace _ (packBlocks y * A)
  map_add' x y := by rw [map_add, Matrix.add_mul, map_add]
  map_smul' r y := by rw [map_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

theorem cqTest_apply (A : Block (U × W)) (y : U → Block W) :
    cqTest A y = matrixTrace _ (packBlocks y * A) := rfl

theorem cqTest_push [Fintype I] (A : Block (U × W)) (f : I → U) (y : I → Block W) :
    cqTest A (push f y) = ∑ i, cqTest A (atom (f i) (y i)) := by
  change cqTest A (∑ i, atom (f i) (y i)) = _
  rw [map_sum]

theorem pack_atom_trace (x : U) (ρ : Block W) :
    matrixTrace _ (packBlocks (atom x ρ)) = matrixTrace W ρ :=
  (pack_trace _).trans (total_atom (matrixTrace W) x ρ)

theorem pack_atom_psd (x : U) (ρ : Block W) (hp : psd ρ) :
    psd (packBlocks (atom x ρ)) :=
  pack_psd (atom_pos (psd_cone W) hp x)

omit [DecidableEq U] in
theorem trace_move_flip (X M A : Block U) :
    matrixTrace _ ((X * M * X - M) * A) = matrixTrace _ (M * (X * A * X - A)) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, map_sub, map_sub]
  congr 1
  change Matrix.trace (X * M * X * A) = Matrix.trace (M * (X * A * X))
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm X, Matrix.mul_assoc, Matrix.mul_assoc]

end Linear

variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq W]

def siteX (W : Type) [DecidableEq W] (i : C ⊕ S) : Block (Label C S × W) :=
  pauliX ((flipAt i).prodCongr (Equiv.refl W))

def deltaX (i : C ⊕ S) (A : Block (Label C S × W)) : Block (Label C S × W) :=
  siteX W i * A * siteX W i - A

def xOsc (i : C ⊕ S) (A : Block (Label C S × W)) : ℝ := ‖deltaX i A‖

theorem xOsc_nonneg (i : C ⊕ S) (A : Block (Label C S × W)) : 0 ≤ xOsc i A :=
  norm_nonneg _

theorem siteX_conjugate (i : C ⊕ S) (A : Block (Label C S × W))
    (x y : Label C S) (u v : W) :
    (siteX W i * A * siteX W i) (x,u) (y,v) = A (flipAt i x,u) (flipAt i y,v) := by
  have hf : Function.Involutive ((flipAt i).prodCongr (Equiv.refl W)) :=
    fun _ => Prod.ext (flipAt_involutive i _) rfl
  rw [siteX, pauliX, rowFlip_sandwich _ hf, one_mul, mul_one]
  rfl

theorem siteX_pack_atom (i : C ⊕ S) (x : Label C S) (ρ : Block W) :
    siteX W i * packBlocks (atom x ρ) * siteX W i = packBlocks (atom (flipAt i x) ρ) := by
  apply Matrix.ext
  rintro ⟨y,u⟩ ⟨z,v⟩
  rw [siteX_conjugate, packBlocks_apply, packBlocks_apply]
  have he : x = flipAt i y ↔ flipAt i x = y := (flipAt_involutive i).eq_iff.symm
  simp only [Equiv.apply_eq_iff_eq, atom_apply, he]
  by_cases h : flipAt i x = y <;> simp only [h, ite_true, ite_false]

theorem cqTest_flip_sub (A : Block (Label C S × W)) (i : C ⊕ S) (x : Label C S)
    (ρ : Block W) :
    cqTest A (atom (flipAt i x) ρ) - cqTest A (atom x ρ) =
      matrixTrace _ (packBlocks (atom x ρ) * deltaX i A) := by
  rw [cqTest_apply, cqTest_apply, ← siteX_pack_atom, ← map_sub, ← Matrix.sub_mul]
  exact trace_move_flip _ _ _

end
end IsingStability.Stopped
