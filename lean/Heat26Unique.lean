import Heat26Continue
import Heat26Solve

/-! # Uniqueness among physical Harris paths on exactly the same marked clock -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

open UniformMark
namespace Schedule
variable {S : Schedule d J h β} {ω : Space d} {a b : Span} {X : Span → Bool → Spin (Fin d → ℤ)}

theorem Good.harris_iff (hg : S.Good ω) {X : Span → Bool → Spin (Fin d → ℤ)} :
    Harris J h β (S.points ω) X ↔ X = S.latticeSpin ω.1 := by
  refine ⟨fun hx => ?_,fun he => he.symm ▸ hg.harris⟩
  have he := hg.2.2.1.same_clock (hg.coherent hx) (fun _ _ => rfl)
  funext t c z
  have h := congrArg (fun y : Shot d J h β (innerRadius z) => y.2 c (innerSite z))
    (he (innerRadius z) t).symm
  change X t c (latticeSite (innerSite z)) = S.latticeSpin ω.1 t c z at h
  rwa [innerSite_lattice] at h

theorem Good.harris_unique (hg : S.Good ω) : ∃! X, Harris J h β (S.points ω) X :=
  ⟨_,hg.harris,fun _ hx => hg.harris_iff.mp hx⟩

theorem Good.harris_solved (hg : S.Good ω) :
    Harris J h β (S.points ω)
      (fun x c z => (solve (fun R t y => (S.cube R t y).1) (innerRadius z) ω.1 x).2 c (innerSite z)) := by
  apply hg.harris_iff.mpr
  funext x c z
  rw [hg.solution]
  rfl

end Schedule

end ClockGrid
end
end IsingStability.Stopped
