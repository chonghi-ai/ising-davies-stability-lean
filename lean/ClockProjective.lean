import ClockCompact
import ProjectClockTower
import ProjectClockLimit
import WindowClosure

/-!
# Simultaneous projective consistency at every finite radius

Only a fixed time is considered. In particular the conclusion has no
temporal coupling or adaptedness condition. No bonding map is assumed
surjective. The limiting total mass is fixed by the clock marginals.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

variable {d : ℕ} {J h β t y : ℝ}

theorem compatible_of_eventual (q : ℕ → CubeLaws d J h β)
    (hq : ∀ i R, CubeWitness d R J h β t y (q i R))
    (hp : ∀ R S : ℕ, ∀ hRS : R ≤ S, ∀ᶠ i in atTop,
      projectJoint _ (clockInclude d hRS) (q i S) = q i R) :
    ∃ Q, CompatibleCubes d J h β t y Q := by
  obtain ⟨Q,φ,hφ,hl⟩ := cube_laws_subsequence q fun i R => cubeWitness_bound (hq i R)
  refine ⟨Q,fun R => cubeWitness_of_tendsto (q:=fun i => q (φ i) R)
    (Eventually.of_forall fun i => hq (φ i) R) (hl R),?_⟩
  intro R S hRS
  have : Nonempty (ClockCube d S) := ⟨clockCentre d S⟩
  funext n u m U
  have hlim := projectJoint_tendsto _ (clockInclude d hRS)
    (clockBins_bounds d J h β) (heatThresholds_one _) (fun i => q (φ i) S) (Q S)
    (fun i => (hq (φ i) S).1) (fun i => (hq (φ i) S).2.1) (hl S) n u m U
  apply tendsto_nhds_unique_of_eventuallyEq hlim (hl R n u m U)
  filter_upwards [hφ.tendsto_atTop.eventually (hp R S hRS)] with i hi
  exact congrFun (congrFun (congrFun (congrFun hi n) u) m) U

/-- For each row i, project from one common outer window to all R ≤ i.
Larger coordinates in that row can be filled independently. -/
theorem compatible_of_separate
    (hw : ∀ R : ℕ, 1 ≤ R → ∃ Q, CubeWitness d R J h β t y Q) :
    ∃ Q, CompatibleCubes d J h β t y Q := by
  choose Q hQ using hw
  let q : ℕ → CubeLaws d J h β := fun i R =>
    projectJoint _ (clockInclude d (show R ≤ max i R + 1 by omega))
      (Q (max i R + 1) (by omega))
  apply compatible_of_eventual q
  · exact fun i R => (hQ _ _).project _
  intro R S hRS
  filter_upwards [eventually_ge_atTop S] with i hi
  have aux (r k : ℕ) (hr : r ≤ i) (hk : r ≤ k+1) (he : k = i) :
      projectJoint _ (clockInclude d hk) (Q (k+1) (by omega)) =
      projectJoint _ (clockInclude d (show r ≤ i+1 by omega)) (Q (i+1) (by omega)) := by
    subst k
    rfl
  have heq (r : ℕ) (hr : r ≤ i) :
      q i r = projectJoint _ (clockInclude d (show r ≤ i+1 by omega)) (Q (i+1) (by omega)) :=
    aux r (max i r) hr (by omega) (max_eq_left hr)
  rw [heq S hi,heq R (hRS.trans hi)]
  exact (hQ (i+1) (by omega)).trans hRS (by omega)

theorem compatible_iff_site (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) :
    CompatibleClockInput d J h β g ↔ SiteClockInput d J h β g := by
  refine ⟨compatible_to_site,fun he t ht => compatible_of_separate fun R hR => ?_⟩
  exact (cubeWitness_iff d R J h β t _).mpr (he t ht R hR)

theorem compatible_iff_marked (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) :
    CompatibleClockInput d J h β g ↔ MarkedClockInput d J h β g :=
  (compatible_iff_site d J h β g).trans (markedClock_iff_siteClock d J h β g).symm

theorem compatible_iff_limit (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (g : ℝ → ℝ) :
    CompatibleClockInput d J h β g ↔ ∀ t, 0 ≤ t → g t = uInfinity d J h β t :=
  (compatible_iff_site d J h β g).trans (siteClock_iff_limit hd J h β hJ hβ g)

theorem uInfinity_compatible (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    CompatibleClockInput d J h β (uInfinity d J h β) :=
  (compatible_iff_limit hd J h β hJ hβ _).mpr fun _ _ => rfl

end
end IsingStability.Stopped

