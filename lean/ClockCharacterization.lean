import ClockLawSandwich
import ClockInterval

/-!
# The scalar observable characterized by finite clock laws

The quantifier order is important. At every observation time and
radius there exists a finite-window law. This does not quantify a
single realization simultaneously over all times and radii.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd hJ hβ

theorem uInfinity_siteClock : SiteClockInput d J h β (uInfinity d J h β) := by
  intro t ht R hr
  exact (siteClockWindow_iff_between _ _ _ _ _ (heatThresholds_mem _)
    (heatThresholds_bounds _ (torusProb_mem J h β)) (heatThresholds_one _) t _ ht).mpr
      (finiteGraphic_sandwich hd J h β hJ hβ t ht R hr)

theorem uInfinity_markedClock : MarkedClockInput d J h β (uInfinity d J h β) :=
  siteClock_marked J h β _ (uInfinity_siteClock hd J h β hJ hβ)

theorem markedClock_iff_limit (g : ℝ → ℝ) :
    MarkedClockInput d J h β g ↔ ∀ t, 0 ≤ t → g t = uInfinity d J h β t := by
  refine ⟨fun hg => marked_identification hd J h β hJ hβ g hg, ?_⟩
  intro he t ht R hR
  have htg := he t ht
  dsimp only
  rw [htg]
  exact uInfinity_markedClock hd J h β hJ hβ t ht R hR

theorem siteClock_iff_limit (g : ℝ → ℝ) :
    SiteClockInput d J h β g ↔ ∀ t, 0 ≤ t → g t = uInfinity d J h β t :=
  (markedClock_iff_siteClock d J h β g).symm.trans (markedClock_iff_limit hd J h β hJ hβ g)

theorem siteClock_iff_cylinders (g : ℝ → ℝ) :
    SiteClockInput d J h β g ↔ ∀ t, 0 ≤ t → ∀ R, 1 ≤ R →
      g t ∈ Set.Icc (finiteGraphic d J h β false t R) (finiteGraphic d J h β true t R) := by
  constructor
  · intro hg t ht R hR
    rw [(siteClock_iff_limit hd J h β hJ hβ g).mp hg t ht]
    exact finiteGraphic_sandwich hd J h β hJ hβ t ht R hR
  · intro hg t ht R hR
    exact (siteClockWindow_iff_between _ _ _ _ _ (heatThresholds_mem _)
      (heatThresholds_bounds _ (torusProb_mem J h β)) (heatThresholds_one _) t _ ht).mpr
      (hg t ht R hR)

end
end IsingStability.Stopped

