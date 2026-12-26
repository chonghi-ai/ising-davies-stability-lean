import ClockMeasureDraw

/-! # Lebesgue pushforward on every fixed finite rational grid -/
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
variable (S : Schedule d J h β)

theorem rational_grid (hd : 0 < d) (R : ℕ) (l : List Time) (hl : valid (l.map asSpan)) :
    ∃ f : Seed → (past d J h β (l.map asSpan)).Atom R,
      (∀ q : Time, seen (asSpan q) (l.map asSpan) → ∀ t : Seed,
        S.sample R q t = shot d J h β (l.map asSpan) R (f t) (asSpan q)) ∧
      (∀ z, MeasurableSet {t | f t = z} ∧ seedLaw {t | f t = z} =
        ENNReal.ofReal ((past d J h β (l.map asSpan)).mass R z)) ∧
      ∀ (Y : Type) (g : (past d J h β (l.map asSpan)).Atom R → Y) (y : Y),
        MeasurableSet {t | g (f t) = y} ∧ seedLaw {t | g (f t) = y} =
          ENNReal.ofReal (pushMass g ((past d J h β (l.map asSpan)).mass R) y) := by
  obtain ⟨n,F,hF,_,hs⟩ := S.finite hd R l hl
  refine ⟨F ∘ S.tower.draw n,hs,fun z => ?_,fun Y g y => ?_⟩
  · rw [← hF]
    exact S.tower.fibre n F z
  rw [← hF,pushMass_trans _ _ _ (S.tower.total n).summable]
  exact S.tower.fibre n (g ∘ F) y

theorem rational_marginal (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (q : Time) :
    ∃ Q, CompatibleCubes d J h β (stamp q) (uInfinity d J h β (stamp q)) Q ∧
      ∀ R z, MeasurableSet {t | S.sample R q t = z} ∧
        seedLaw {t | S.sample R q t = z} = ENNReal.ofReal (clockJointMass _ (Q R) z) := by
  obtain ⟨Q,hQ,he⟩ := S.marginal hd hJ hb q
  refine ⟨Q,hQ,fun R z => ?_⟩
  obtain ⟨n,f,hf,hg⟩ := he R
  rw [funext hg,← hf]
  exact S.tower.fibre n f z

end Schedule

end ClockGrid
end
end IsingStability.Stopped
