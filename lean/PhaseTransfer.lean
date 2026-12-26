import PhaseLimit
import GraphIdentification

/-!
# From two signed origin means to the gap

The means on the tori have separately proved limits. To compare those
limits with another infinite system one needs an identification input.
For the gap alone, a marked-clock realization of the half-difference
also suffices. Neither route asserts a process construction.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

def MeanRelaxation (m : Bool → ℝ → ℝ) : Prop :=
  ∃ z C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a t, 0 ≤ t → |m a t - z| ≤ C * Real.exp (-c*t)

def MeanBridge (d : ℕ) (J h β : ℝ) (m : Bool → ℝ → ℝ) : Prop :=
  ∀ a t, 0 ≤ t → Tendsto (sideMean d J h β a t) atTop (𝓝 (m a t))

theorem relaxation_of_mean_difference (m : Bool → ℝ → ℝ) (g : ℝ → ℝ)
    (he : ∀ t, 0 ≤ t → m true t - m false t = 2*g t)
    (hr : MeanRelaxation m) : GapRelaxation g := by
  obtain ⟨z,C,c,hC,hc,hb⟩ := hr
  refine ⟨C,c,hC,hc,fun t ht => ?_⟩
  linarith only [he t ht,(abs_le.mp (hb true t ht)).2,(abs_le.mp (hb false t ht)).1]

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd

theorem mean_bridge_iff (m : Bool → ℝ → ℝ) : MeanBridge d J h β m ↔
    ∀ a t, 0 ≤ t → m a t = phaseMean d J h β a t := by
  constructor
  · exact fun he a t ht => tendsto_nhds_unique (he a t ht) (sideMean_tendsto hd J h β a t ht)
  · intro he a t ht
    rw [he a t ht]
    exact sideMean_tendsto hd J h β a t ht

theorem mean_relaxation_of_bridge (m : Bool → ℝ → ℝ)
    (he : MeanBridge d J h β m) (hr : MeanRelaxation m) :
    MeanRelaxation (phaseMean d J h β) := by
  obtain ⟨z,C,c,hC,hc,hb⟩ := hr
  refine ⟨z,C,c,hC,hc,fun a t ht => ?_⟩
  rw [← (mean_bridge_iff hd J h β m).mp he a t ht]
  exact hb a t ht

include hJ hβ

theorem phase_mean_relaxation (hr : MeanRelaxation (phaseMean d J h β)) :
    GapRelaxation (uInfinity d J h β) :=
  relaxation_of_mean_difference _ _ (phaseMean_gap hd J h β hJ hβ) hr

theorem marked_mean_relaxation (m : Bool → ℝ → ℝ)
    (he : MarkedClockInput d J h β (fun t => (m true t - m false t)/2))
    (hr : MeanRelaxation m) : GapRelaxation (uInfinity d J h β) := by
  refine relaxation_of_mean_difference m _ (fun t ht => ?_) hr
  rw [← marked_identification hd J h β hJ hβ _ he t ht]
  ring

end
end IsingStability.Stopped
