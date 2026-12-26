import UniformMarkLift
import ClockCharacterization

/-! # Real marks at each finite window and the identification criterion -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


/-- This quantifies one joint measure family at each fixed time and window,
with no consistency requirement across different windows or observation times. -/
def Input (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (R : ℕ), 1 ≤ R →
    let b := 2*R+3
    let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
    let p := torusProb (d := d) (b := b) J h β
    Window p (torusDepth x) (R+1) x t (g t)

theorem input_iff_siteClock (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) :
    Input d J h β g ↔ SiteClockInput d J h β g := by
  constructor
  · intro hI t ht R hR
    exact window_to_site _ (heatThresholds_one _) (heatThresholds_bounds _ (torusProb_mem J h β))
      _ _ _ _ _ ht _ (hI t ht R hR)
  · intro hI t ht R hR
    exact site_to_window _ (heatThresholds_one _) (heatThresholds_bounds _ (torusProb_mem J h β))
      _ (heatThresholds_mem _) _ _ _ _ _ (hI t ht R hR)

theorem input_iff_marked (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) :
    Input d J h β g ↔ MarkedClockInput d J h β g :=
  (input_iff_siteClock d J h β g).trans (markedClock_iff_siteClock d J h β g).symm

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (g : ℝ → ℝ)
include hd hJ hβ

theorem exists_limit : Input d J h β (uInfinity d J h β) :=
  (input_iff_siteClock d J h β _).mpr (uInfinity_siteClock hd J h β hJ hβ)

theorem input_iff_limit :
    Input d J h β g ↔ ∀ t, 0 ≤ t → g t = uInfinity d J h β t :=
  (input_iff_siteClock d J h β g).trans (siteClock_iff_limit hd J h β hJ hβ g)

theorem identification (hg : Input d J h β g) (t : ℝ) (ht : 0 ≤ t) :
    g t = uInfinity d J h β t :=
  (input_iff_limit hd J h β hJ hβ g).mp hg t ht

end UniformMark
end
end IsingStability.Stopped
