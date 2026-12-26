import Plus31Cube
import Minus31Law
import PhaseInvariant
import ThinOrder
import ThinSpin

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

open SL
variable {d R t : ℕ}

def chart (d t : ℕ) : ↥(phaseCube d t) ≃ ↥(cube d t) := by
  let f (i : ↥(phaseCube d t)) : ↥(cube d t) :=
    ⟨phaseEmbed i.val,(cube_mem _).mpr (show phaseEmbed i.val ∈
      {x : PhaseSite d | ∀ j, |x j| ≤ (t:ℤ)} by rw [← phaseEmbed_range];exact ⟨i,rfl⟩)⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (phaseEmbed_injective d t
    (congrArg Subtype.val h)),?_⟩
  intro i
  have hi : i.val ∈ Set.range (fun j : ↥(phaseCube d t) => phaseEmbed j.val) := by
    rw [phaseEmbed_range]
    exact (cube_mem i.val).mp i.property
  obtain ⟨j,hj⟩ := hi
  exact ⟨j,Subtype.ext hj⟩

theorem chart_val (i : ↥(phaseCube d t)) : (chart d t i).val = phaseEmbed i.val := rfl

def nest (d : ℕ) (ht : t ≤ R) : ↥(phaseCube d t) ↪ ↥(phaseCube d R) where
  toFun i := (chart d R).symm ⟨_,cube_sub d ht (chart d t i).property⟩
  inj' := by
    intro i j h
    exact (chart d t).injective (Subtype.ext (congrArg (fun v : ↥(cube d R) => v.val) ((chart d R).symm.injective h)))

theorem nest_embed (ht : t ≤ R) (i : ↥(phaseCube d t)) :
    phaseEmbed (nest d ht i).val = phaseEmbed i.val := by
  rw [← chart_val,← chart_val]
  exact congrArg Subtype.val ((chart d R).apply_symm_apply _)

theorem nest_origin (d : ℕ) (ht : t ≤ R) : nest d ht (phaseOrigin d t) = phaseOrigin d R := by
  apply Subtype.ext
  apply phaseEmbed_injective d R
  rw [nest_embed,phaseEmbed_center,phaseEmbed_center]

theorem nest_patch (ht : t ≤ R) {x : Spin ↥(phaseCube d t)} {y : Spin ↥(phaseCube d R)}
    (h : ∀ i, y (nest d ht i) ≤ x i) :
    cubePatch true y ≤ cubePatch true x := by
  intro z
  by_cases hz : ∀ j, |z j| ≤ (t:ℤ)
  · have hu : z ∈ Set.range (fun i : ↥(phaseCube d t) => phaseEmbed i.val) := by
      rw [phaseEmbed_range]; exact hz
    obtain ⟨i,rfl⟩ := hu
    dsimp only
    rw [cubePatch_inside,← nest_embed ht i,cubePatch_inside]
    exact h i
  rw [cubePatch_outside _ _ _ hz]
  exact Bool.le_true _

end
end IsingStability.Stopped.Susc.Free.Light
