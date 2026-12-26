import PhaseRates
import FrozenMarkov

/-!
# Centered cubes in the integer lattice

Encode a cube of side 2r+1 as the interior of a torus of side 2r+3.
The one-site collar absorbs every outgoing edge. A nearest-neighbour
update in the cube is exactly the lattice reset with fixed exterior.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev PhaseBox (d r : ℕ) := TorusSite d (2*r+3)

def phaseCube (d r : ℕ) : Finset (PhaseBox d r) :=
  Finset.univ.filter fun x => ∀ j, 1 ≤ (x j).val ∧ (x j).val ≤ 2*r+1

variable {d r : ℕ}

theorem phaseCube_mem (x : PhaseBox d r) :
    x ∈ phaseCube d r ↔ ∀ j, 1 ≤ (x j).val ∧ (x j).val ≤ 2*r+1 := by simp [phaseCube]

def phaseOrigin (d r : ℕ) : ↥(phaseCube d r) :=
  ⟨fun _ => ⟨r+1,by omega⟩,(phaseCube_mem _).mpr fun _ => by dsimp; omega⟩

def phaseEmbed (x : PhaseBox d r) : PhaseSite d :=
  fun j => (x j).val - ((r:ℤ)+1)

theorem phaseEmbed_injective (d r : ℕ) :
    Function.Injective (phaseEmbed (d := d) (r := r)) := by
  intro x y h
  funext j
  apply Fin.ext
  have he := congrFun h j
  unfold phaseEmbed at he
  omega

theorem phaseEmbed_center (d r : ℕ) : phaseEmbed (phaseOrigin d r).val = 0 := by
  funext j
  simp [phaseEmbed,phaseOrigin]

theorem phaseEmbed_range (d r : ℕ) :
    Set.range (fun x : ↥(phaseCube d r) => phaseEmbed x.val) =
      {y : PhaseSite d | ∀ j, |y j| ≤ (r:ℤ)} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ j
    have hm := (phaseCube_mem _).mp x.property j
    dsimp only [phaseEmbed]
    rw [abs_le]
    omega
  · intro hy
    have hx (j : Fin d) := abs_le.mp (hy j)
    let x : PhaseBox d r :=
      fun j => ⟨(y j + r + 1).toNat, by have := hx j; omega⟩
    have hm : x ∈ phaseCube d r := by
      apply (phaseCube_mem _).mpr
      intro j
      have := hx j
      dsimp only [x]
      omega
    refine ⟨⟨x,hm⟩,?_⟩
    funext j
    have := hx j
    dsimp only [phaseEmbed,x]
    omega

theorem phaseEmbed_move (x : ↥(phaseCube d r)) (k : Fin d × Bool) :
    phaseEmbed (torusMove x.val k) = phaseMove (phaseEmbed x.val) k := by
  funext j
  by_cases h : j = k.1
  · subst j
    have hm := (phaseCube_mem _).mp x.property k.1
    simp only [phaseEmbed, torusMove, phaseMove, Function.update_self]
    unfold coordMove
    split_ifs <;> dsimp only <;> omega
  · simp [phaseEmbed,torusMove,phaseMove,h]

def phaseRead (z : Spin (PhaseBox d r)) : Spin (PhaseSite d) :=
  Function.extend phaseEmbed z (fun _ => false)

theorem phaseRead_embed (z : Spin (PhaseBox d r)) (x : PhaseBox d r) :
    phaseRead z (phaseEmbed x) = z x :=
  (phaseEmbed_injective d r).extend_apply _ _ _

theorem phaseField_cube (J h : ℝ) (x : ↥(phaseCube d r)) (z : Spin (PhaseBox d r)) :
    phaseField J h (phaseEmbed x.val) (phaseRead z) = graphField torusNbr J h x.val z := by
  rw [phaseField,graphField,torusNbr_image (by omega),Finset.sum_image
    (torusMove_inj (by omega) x.val).injOn]
  simp only [← phaseEmbed_move, phaseRead_embed]

theorem phaseReset_cube (J h β : ℝ) (τ : Spin (PhaseBox d r))
    (x : ↥(phaseCube d r)) (σ : Spin ↥(phaseCube d r)) :
    phaseReset J h β (phaseEmbed x.val)
      (phaseRead (supportPatch (fun k => k ∈ phaseCube d r) τ σ)) true =
      frozenProb J h β (phaseCube d r) τ x σ := by
  rw [phaseReset,phaseField_cube]
  rfl

end
end IsingStability.Stopped
