import ClockLawJoint
import GraphIdentification

/-!
# From site clocks to identification of an observable

These are separate finite marginals, with no consistency requirement
between distinct windows or observation times. Applying the result to an
independently constructed process requires proving that those marginals
describe that process.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def SiteClockInput (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (R : ℕ), 1 ≤ R →
    let b := 2*R+3
    let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
    let p := torusProb (d := d) (b := b) J h β
    SiteClockWindow (heatThresholds p) p (torusDepth x) (R+1) x t (g t)

variable {d : ℕ} (J h β : ℝ) (g : ℝ → ℝ)

theorem siteClock_marked (hg : SiteClockInput d J h β g) : MarkedClockInput d J h β g := by
  intro t ht R hR
  exact siteClock_window _ _ _ _ _ (heatThresholds_mem _) _ _ (hg t ht R hR)

theorem siteClock_identification (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hg : SiteClockInput d J h β g) (t : ℝ) (ht : 0 ≤ t) :
    g t = uInfinity d J h β t :=
  marked_identification hd J h β hJ hβ g (siteClock_marked J h β g hg) t ht

end
end IsingStability.Stopped

