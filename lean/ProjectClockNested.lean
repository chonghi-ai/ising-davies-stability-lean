import ProjectClockHistory
import ClockInterval

/-!
# Nested bounds for every pair of radii on the Ising lattice

The torus label alphabet is restricted along the signed chart. Its
mark partition is independent of the side length.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d R S : ℕ}

theorem clockInclude_active (hRS : R ≤ S) (x : ClockCube d R)
    (hx : torusDepth (clockCentre d R) x < R+1) :
    torusDepth (clockCentre d S) (clockInclude d hRS x) < S+1 := by
  rw [clockInclude_depth]
  omega

theorem finiteGraphic_nested (d : ℕ) (J h β t : ℝ) (ht : 0 ≤ t) (hRS : R ≤ S) :
    finiteGraphic d J h β false t R ≤ finiteGraphic d J h β false t S ∧
    finiteGraphic d J h β true t S ≤ finiteGraphic d J h β true t R := by
  let p := torusProb (d := d) (b := 2*R+3) J h β
  let q := torusProb (d := d) (b := 2*S+3) J h β
  have he : heatThresholds q = heatThresholds p :=
    clockThresholds_eq d (by omega) (by omega) J h β
  have hc := clockRead_nested (clockInclude d hRS) (heatThresholds p) p q
    (torusDepth (clockCentre d R)) (torusDepth (clockCentre d S)) (R+1) (S+1)
    (clockInclude_active hRS) (clockInclude_prob hRS J h β)
    (heatThresholds_bounds p (torusProb_mem J h β)) (heatThresholds_one p) (clockCentre d R) t ht
  rw [clockInclude_centre] at hc
  unfold finiteGraphic
  dsimp only
  unfold q p at he
  rw [he]
  exact hc

theorem finiteGraphic_interval_anti (d : ℕ) (J h β t : ℝ) (ht : 0 ≤ t) :
    Antitone (fun R => Set.Icc (finiteGraphic d J h β false t R)
      (finiteGraphic d J h β true t R)) := by
  intro R S hRS
  have h := finiteGraphic_nested d J h β t ht hRS
  exact Set.Icc_subset_Icc h.1 h.2

end
end IsingStability.Stopped

