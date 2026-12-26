import ProjectClockPush
import WindowCounterAdjacent

/-!
# A joint pushforward necessarily preserves the one-site terminal marginal

This checks the obstruction against the countable fibre sum defining the
actual joint projection.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem projectJoint_plusCompatible (s : Finset ℝ) (e : A ↪ B) (Q : ClockJoint B s)
    (hn : ∀ n u m U, 0 ≤ Q n u m U) (hsum : Summable (clockJointMass s Q)) :
    PlusCompatible e (projectJoint s e Q) Q := by
  intro i
  let F : ClockAtom A s → ℝ := fun z => if z.2 true i then 1 else 0
  have hF (z : ClockAtom A s) : F z ∈ Set.Icc (0:ℝ) 1 := by
    unfold F
    split <;> simp
  let G : ClockAtom B s → ℝ := fun z => clockJointMass s Q z * F (clipAtom s e z)
  have hG (z : ClockAtom B s) : 0 ≤ G z :=
    mul_nonneg (hn _ _ _ _) (hF _).1
  have hs : Summable G :=
    Summable.of_nonneg_of_le hG (fun z => mul_le_of_le_one_right
      (hn _ _ _ _) (hF (clipAtom s e z)).2) hsum
  have hp := projectJoint_test s e Q hsum F hs.hasSum
  refine ⟨∑' z, G z, ?_, ?_⟩
  · let f : ClockAtom A s → ℝ := fun z => clockJointMass s (projectJoint s e Q) z * F z
    have hn' (z : ClockAtom A s) : 0 ≤ f z :=
      mul_nonneg (projectJoint_nonneg s e Q hn _ _ _ _) (hF z).1
    exact (clockAtom_hasSum s f hn' _).mp hp
  · exact (clockAtom_hasSum s G hG _).mp hs.hasSum

end
end IsingStability.Stopped
