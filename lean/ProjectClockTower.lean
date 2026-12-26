import ProjectClockTrans

/-! # Consistent laws up to any prescribed finite radius -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d R S T : ℕ} {J h β t y : ℝ}

theorem clockInclude_refl (d R : ℕ) : clockInclude d (le_refl R) = Function.Embedding.refl _ := by
  apply Function.Embedding.ext
  intro x
  apply (clockInclude d (le_refl R)).injective
  exact clockInclude_trans (le_refl R) (le_refl R) x

theorem CubeWitness.trans {Q : ClockJoint (ClockCube d T) (clockBins d J h β)}
    (hQ : CubeWitness d T J h β t y Q) (hRS : R ≤ S) (hST : S ≤ T) :
    projectJoint _ (clockInclude d hRS) (projectJoint _ (clockInclude d hST) Q) =
      projectJoint _ (clockInclude d (hRS.trans hST)) Q := by
  have e : (clockInclude d hRS).trans (clockInclude d hST) = clockInclude d (hRS.trans hST) :=
    Function.Embedding.ext (clockInclude_trans hRS hST)
  rw [projectJoint_trans _ _ _ _ hQ.summable,e]

theorem CubeWitness.tower {Q : ClockJoint (ClockCube d T) (clockBins d J h β)}
    (hQ : CubeWitness d T J h β t y Q) :
    ∃ q : ∀ R : ℕ, R ≤ T → ClockJoint (ClockCube d R) (clockBins d J h β),
      q T le_rfl = Q ∧ (∀ R hR, CubeWitness d R J h β t y (q R hR)) ∧
      ∀ R S (hRS : R ≤ S) (hST : S ≤ T),
        projectJoint _ (clockInclude d hRS) (q S hST) = q R (hRS.trans hST) := by
  refine ⟨fun _ hR => projectJoint _ (clockInclude d hR) Q, ?_, fun _ hR => hQ.project hR,
    fun _ _ hRS hST => hQ.trans hRS hST⟩
  dsimp only
  rw [clockInclude_refl,projectJoint_id]

theorem clockTower_finite (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 ≤ t) (T : ℕ) :
    ∃ q : ∀ R : ℕ, R ≤ T → ClockJoint (ClockCube d R) (clockBins d J h β),
      (∀ R hR, CubeWitness d R J h β t (uInfinity d J h β t) (q R hR)) ∧
      ∀ R S (hRS : R ≤ S) (hST : S ≤ T),
        projectJoint _ (clockInclude d hRS) (q S hST) = q R (hRS.trans hST) := by
  obtain ⟨Q,hQ⟩ := cubeWitness_exists hd (Nat.succ_pos T) J h β hJ hβ t ht
  obtain ⟨q,_,hw,hc⟩ := (hQ.project (Nat.le_succ T)).tower
  exact ⟨q,hw,hc⟩

end
end IsingStability.Stopped

