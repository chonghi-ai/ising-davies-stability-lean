import ClockMeasureApprox

/-! # Measurability and schedule independence of real-time observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


namespace Schedule
variable (S T : Schedule d J h β) {I Y : Type} [Fintype I]

theorem readings_match (R : ℕ) (t : Seed) (x : I → Span) :
    ∀ᶠ n in atTop, (fun i => S.localState R t (approach (x i) n)) =
      fun i => S.path R t (x i) := by
  have h (i : I) : ∀ᶠ n in atTop, S.localState R t (approach (x i) n) = S.path R t (x i) := by
    obtain ⟨r,hr,he⟩ := S.path_germ R t (x i)
    filter_upwards [approach_right (x i) r hr] with n hn
    exact he _ hn.1 hn.2
  exact (eventually_all.2 h).mono fun _ hn => funext hn

def pathEvent (R : ℕ) (x : I → Span) (g : (I → Local d J h β R) → Y) (y : Y) : Set Seed :=
  {t | g (fun i => S.path R t (x i)) = y}

theorem path_limit (hd : 0 < d) (R : ℕ) (x : I → Span)
    (g : (I → Local d J h β R) → Y) (y : Y) :
    MeasurableSet (S.pathEvent R x g y) ∧
    Tendsto (fun n => seedLaw (S.readEvent R (fun i => approach (x i) n) g y))
      atTop (𝓝 (seedLaw (S.pathEvent R x g y))) := by
  refine stable_events _ _ (fun n => (S.read_invariant S hd R _ g y).1) ?_
  intro t
  filter_upwards [S.readings_match R t x] with n hn
  simp only [readEvent,pathEvent,Set.mem_ofPred_eq,hn]

theorem path_invariant (hd : 0 < d) (R : ℕ) (x : I → Span)
    (g : (I → Local d J h β R) → Y) (y : Y) :
    seedLaw (S.pathEvent R x g y) = seedLaw (T.pathEvent R x g y) := by
  exact tendsto_nhds_unique_of_eventuallyEq (S.path_limit hd R x g y).2 (T.path_limit hd R x g y).2
    (.of_forall fun _ => (S.read_invariant T hd R _ g y).2)

theorem path_measurable (hd : 0 < d) (R : ℕ) (x : I → Span)
    [MeasurableSpace Y] (g : (I → Local d J h β R) → Y) :
    Measurable (fun t => g (fun i => S.path R t (x i))) := by
  intro A _
  exact (S.path_limit hd R x (fun z => g z ∈ A) True).1.congr (by ext; simp [pathEvent])

end Schedule

end ClockGrid
end
end IsingStability.Stopped
