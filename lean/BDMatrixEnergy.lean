import BDMatrixSpec

/-! # Full frozen energy and the induced Ising model differ only by a constant -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def bdSiteField (i : ↥I) : ℝ := h + J * frozenField I τ i

def inducedEnergy (g : ↥I → ℝ) (x : Spin ↥I) : ℝ :=
  isingEnergy (fun i j => J * bdAdj I i j) g x

theorem bd_induced_field (i : ↥I) (x : Spin ↥I) :
    isingField (fun k j => J * bdAdj I k j) (bdSiteField J h I τ) i x =
    graphField torusNbr J h i.val (supportPatch (fun k => k ∈ I) τ x) := by
  let a := supportPatch (fun k => k ∈ I) τ x
  have he : (∑ j, bdAdj I i j * spinSign (x j)) =
      ∑ k ∈ torusNbr i.val ∩ I, spinSign (a k) := by
    rw [← bdAdj_row I i (fun k => spinSign (a k))]
    exact Finset.sum_congr rfl fun j _ => by
      dsimp [a]
      rw [supportPatch_pos _ _ _ _ j.property]
  have hu : (∑ k ∈ torusNbr i.val \ I, spinSign (a k)) = frozenField I τ i :=
    Finset.sum_congr rfl fun k hk =>
      congrArg spinSign (supportPatch_neg _ _ _ k (Finset.mem_sdiff.mp hk).2)
  simp only [isingField,bdSiteField,mul_assoc,← Finset.mul_sum,graphField]
  rw [← (torusNbr i.val).sum_inter_add_sum_sdiff I,he,hu]
  ring

theorem bd_frozen_energy_shift (hl : 3 ≤ L) (x y : Spin ↥I) :
    frozenEnergy J h I τ x - inducedEnergy J I (bdSiteField J h I τ) x =
    frozenEnergy J h I τ y - inducedEnergy J I (bdSiteField J h I τ) y := by
  refine spin_flip_const (fun z => frozenEnergy J h I τ z -
    inducedEnergy J I (bdSiteField J h I τ) z) ?_ x y
  intro i z
  have e := isingEnergy_flip (fun k j => J * bdAdj I k j) (bdSiteField J h I τ)
    (fun k j => by rw [bdAdj_symm I k j]) i
    (by simp [bdAdj,torusNbr_loopless hl]) z
  have hu := torusLoss_eq_energy_diff hl J h i.val (supportPatch (fun k => k ∈ I) τ z)
  rw [bd_induced_field J h I τ i z] at e
  rw [torusLoss,supportPatch_pos _ _ _ _ i.property] at hu
  rw [hu] at e
  simp only [frozenEnergy, frozenPatch_flip, inducedEnergy]
  rw [show fullFlip i z = Function.update z i (!(z i)) from rfl]
  linarith only [e]

theorem bd_induced_quadratic (g : ↥I → ℝ) (x : Spin ↥I) :
    inducedEnergy J I g x =
      -(J * ((spinSign ∘ x) ⬝ᵥ (bdAdj I).mulVec (spinSign ∘ x))) / 2 -
        g ⬝ᵥ (spinSign ∘ x) := by
  simp only [inducedEnergy, isingEnergy, isingBond, Matrix.mulVec,dotProduct,Function.comp_apply,
    Finset.mul_sum,mul_assoc]
  simp only [mul_left_comm J]

end
end IsingStability.Stopped

