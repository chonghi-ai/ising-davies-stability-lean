import WindowCounterMarginal
import ProjectClockChart
import ClockCharacterization

/-!
# A finite-window law which has no lift to any larger radius

The witness has the correct central disagreement, for every allowed time.
The obstruction concerns retention of the terminal exterior spins.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d R S : ℕ}

theorem clockCube_outer (hd : 0 < d) (R : ℕ) :
    ∃ i : ClockCube d R, torusDepth (clockCentre d R) i = R+1 := by
  let j : Fin d := ⟨0,hd⟩
  refine ⟨Function.update (clockCentre d R) j ⟨R+1,by omega⟩, ?_⟩
  unfold torusDepth
  rw [Finset.sum_eq_single j]
  · rw [Function.update_self]
    simp only [coordDist,coordGap,clockCentre]
    omega
  · intro a _ ha
    rw [Function.update_of_ne ha]
    simp [coordDist,coordGap]
  · simp

abbrev CubeClockLaw (d R : ℕ) (J h β : ℝ) :=
  ClockJoint (ClockCube d R) (heatThresholds (torusProb (d := d) (b := 2*R+3) J h β))

def CubeClockWitness (d R : ℕ) (J h β t : ℝ) (q : CubeClockLaw d R J h β) : Prop :=
  let p := torusProb (d := d) (b := 2*R+3) J h β
  let x := clockCentre d R
  WindowWitness (heatThresholds p) p (torusDepth x) (R+1) x t (uInfinity d J h β t) q

theorem cubeClock_exists (hd : 0 < d) (hR : 1 ≤ R) (J h β : ℝ) (hJ : 0 ≤ J)
    (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    ∃ q, CubeClockWitness d R J h β t q :=
  uInfinity_siteClock hd J h β hJ hβ t ht R hR

theorem clock_obstruct_all_larger (hd : 0 < d) (hR : 1 ≤ R)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    ∃ q, CubeClockWitness d R J h β t q ∧
      ∀ S, ∀ hRS : R < S, ∀ Q, CubeClockWitness d S J h β t Q →
        ¬ PlusCompatible (clockInclude d hRS.le) q Q := by
  obtain ⟨i,hi⟩ := clockCube_outer hd R
  obtain ⟨q,hq⟩ := cubeClock_exists hd hR J h β hJ hβ t ht
  refine ⟨resetLaw i q, WindowWitness.reset hq ?_ i hi.ge, ?_⟩
  · rw [torusDepth_self]
    omega
  · intro S hRS Q hQ
    apply reset_incompatible i q _ hQ
    rw [clockInclude_depth,hi]
    omega

theorem adjacent_terminal_obstruction (hd : 0 < d) (hR : 1 ≤ R)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    (∃ Q, CubeClockWitness d (R+1) J h β t Q) ∧
    ∃ q, CubeClockWitness d R J h β t q ∧
      ∀ Q, CubeClockWitness d (R+1) J h β t Q →
        ¬ PlusCompatible (clockInclude d (Nat.le_succ R)) q Q := by
  obtain ⟨q,hq,h⟩ := clock_obstruct_all_larger hd hR J h β hJ hβ t ht
  exact ⟨cubeClock_exists hd (by omega) J _ β hJ hβ t ht, q,hq, h _ (Nat.lt_succ_self R)⟩

end
end IsingStability.Stopped
