import ProjectClockSupport
import ClockCharacterization

/-!
# A common mark alphabet and the genuine projected Ising laws

Every window of side at least three has the same heat-bath thresholds.
Using the side-three alphabet avoids transports between successive radii.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def clockBins (d : ℕ) (J h β : ℝ) : Finset ℝ :=
  heatThresholds (torusProb (d := d) (b := 3) J h β)

abbrev CubeWitness (d R : ℕ) (J h β t y : ℝ)
    (Q : ClockJoint (ClockCube d R) (clockBins d J h β)) : Prop :=
  WindowWitness (clockBins d J h β) (torusProb J h β)
    (torusDepth (clockCentre d R)) (R+1) (clockCentre d R) t y Q

theorem clockBins_eq (d R : ℕ) (J h β : ℝ) :
    clockBins d J h β = heatThresholds (torusProb (d := d) (b := 2*R+3) J h β) :=
  clockThresholds_eq d le_rfl (by omega) J h β

theorem clockBins_mem {d R : ℕ} (J h β : ℝ) (i : ClockCube d R) (σ : Spin (ClockCube d R)) :
    torusProb J h β i σ ∈ clockBins d J h β := by
  rw [clockBins_eq d R]
  exact heatThresholds_mem _ _ _

theorem clockBins_bounds (d : ℕ) (J h β : ℝ) :
    ∀ v ∈ clockBins d J h β, v ∈ Set.Icc (0:ℝ) 1 :=
  heatThresholds_bounds _ (torusProb_mem J h β)

theorem cubeWitness_iff (d R : ℕ) (J h β t y : ℝ) :
    (∃ Q, CubeWitness d R J h β t y Q) ↔
      SiteClockWindow (heatThresholds (torusProb (d := d) (b := 2*R+3) J h β))
        (torusProb J h β) (torusDepth (clockCentre d R)) (R+1) (clockCentre d R) t y := by
  unfold CubeWitness
  rw [clockBins_eq d R]
  rfl

variable {d R S : ℕ} {J h β t y : ℝ}
    {Q : ClockJoint (ClockCube d S) (clockBins d J h β)}

theorem cubeWitness_exists (hd : 0 < d) (hR : 1 ≤ R) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    ∃ q, CubeWitness d R J h β t (uInfinity d J h β t) q :=
  (cubeWitness_iff d R J h β t _).mpr (uInfinity_siteClock hd J h β hJ hβ t ht R hR)

theorem CubeWitness.summable (hQ : CubeWitness d S J h β t y Q) :
    Summable (clockJointMass (clockBins d J h β) Q) := by
  have : Nonempty (ClockCube d S) := ⟨clockCentre d S⟩
  exact clockJointMass_summable _ Q (clockBins_bounds d J h β)
    (heatThresholds_one _) hQ.1 hQ.2.1

theorem CubeWitness.project (hQ : CubeWitness d S J h β t y Q) (hRS : R ≤ S) :
    CubeWitness d R J h β t y (projectJoint _ (clockInclude d hRS) Q) := by
  apply projectJoint_witness _ _ _ _ _ _ _ _ Q
    (clockInclude_active hRS) (clockInclude_prob hRS J h β)
    (clockBins_mem J h β) (clockBins_mem J h β)
    (clockBins_bounds d J h β) (heatThresholds_one _)
  rw [clockInclude_centre]
  exact hQ

end
end IsingStability.Stopped

