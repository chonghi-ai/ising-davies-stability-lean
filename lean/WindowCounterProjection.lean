import ProjectClockCube
import WindowCounterPush

/-!
# Non-surjectivity of the joint projection on actual Ising witnesses

A common mark alphabet identifies the laws at different radii.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d R S : ℕ} {J h β t y : ℝ}

theorem cubeWitness_no_lift (hd : 0 < d) (hw : ∃ q, CubeWitness d R J h β t y q) :
    ∃ q, CubeWitness d R J h β t y q ∧
      ∀ S, ∀ hRS : R < S, ∀ Q, CubeWitness d S J h β t y Q →
        projectJoint _ (clockInclude d hRS.le) Q ≠ q := by
  obtain ⟨i,hi⟩ := clockCube_outer hd R
  obtain ⟨q,hq⟩ := hw
  refine ⟨resetLaw i q, hq.reset ?_ i hi.ge, ?_⟩
  · rw [torusDepth_self]
    omega
  · intro S hRS Q hQ he
    have hp := projectJoint_plusCompatible _ (clockInclude d hRS.le) Q hQ.1 hQ.summable
    rw [he] at hp
    exact reset_incompatible i q _ hQ (by rw [clockInclude_depth,hi]; omega) hp

theorem cubeWitness_not_surjective (hd : 0 < d) (hRS : R < S)
    (hw : ∃ q, CubeWitness d R J h β t y q) :
    ¬ Function.Surjective (fun Q : {Q // CubeWitness d S J h β t y Q} =>
      (⟨projectJoint _ (clockInclude d hRS.le) Q.val, Q.property.project hRS.le⟩ :
        {q // CubeWitness d R J h β t y q})) := by
  obtain ⟨q,hq,hbad⟩ := cubeWitness_no_lift hd hw
  intro hf
  obtain ⟨Q,he⟩ := hf ⟨q,hq⟩
  exact hbad S hRS Q.val Q.property (congrArg Subtype.val he)

theorem adjacent_not_surjective (hd : 0 < d) (hR : 1 ≤ R)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Function.Surjective (fun Q : {Q // CubeWitness d (R+1) J h β t (uInfinity d J h β t) Q} =>
      (⟨projectJoint _ (clockInclude d (Nat.le_succ R)) Q.val, Q.property.project (Nat.le_succ R)⟩ :
        {q // CubeWitness d R J h β t (uInfinity d J h β t) q})) :=
  cubeWitness_not_surjective hd (Nat.lt_succ_self R) (cubeWitness_exists hd hR J h β hJ hβ t ht)

end
end IsingStability.Stopped
