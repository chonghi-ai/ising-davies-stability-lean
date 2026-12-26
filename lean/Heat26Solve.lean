import Heat26Project
import Heat26Event

/-! # Recovery of a unique coherent two-sign heat history -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

variable {W : Prefixes Ω d J h β} {t : Ω}

theorem GoodPrefixes.coherent (hc : GoodPrefixes W t) : CoherentPath (solve W) t := by
  refine ⟨fun R => (hc.word _ _).trans (hc.start R),solve_legal W t,?_,?_⟩
  · intro R U hr x
    let V := max (R + layer W R t x) (U + layer W U t x)
    have hz := finiteShot_legal (W V t x)
    rw [hc.large (le_max_left _ _) hz rfl,hc.large (le_max_right _ _) hz rfl,shield_trans]
  intro R x y hxy
  let V := max (R + layer W R t x) (R + layer W R t y)
  obtain ⟨w,hw⟩ := hc.next V x y hxy
  rw [hc.large (le_max_left _ _) (finiteShot_legal (W V t x)) rfl,
    hc.large (le_max_right _ _) (finiteShot_legal (W V t y)) rfl,← hw]
  exact (finiteShot_prefix (W V t x) w).clip _

theorem GoodPrefixes.cones (hc : GoodPrefixes W t) : FiniteCones (solve W) t := by
  refine ⟨hc.coherent,fun R T => ?_⟩
  filter_upwards [hc.safe R T] with U hU
  obtain ⟨hr,hn⟩ := hU
  exact ⟨hr,fun x hx => hc.coherent.determines hr hx (by rwa [hc.word])⟩

theorem GoodPrefixes.unique (hc : GoodPrefixes W t)
    {Ω' : Type} {Q : Paths Ω' d J h β} {u : Ω'} (hq : CoherentPath Q u)
    (he : ∀ R x, W R t x = (Q R u x).1) :
    ∀ R x, solve W R t x = Q R u x :=
  hc.cones.same_clock hq (fun R x => (hc.word R x).trans (he R x))

open UniformMark in
theorem Schedule.Good.solution {S : Schedule d J h β} {ω : Space d} (hg : S.Good ω) :
    ∀ R x, solve (fun R t x => (S.cube R t x).1) R ω.1 x = S.cube R ω.1 x :=
  hg.prefixes.unique hg.2.2.1.1 (fun _ _ => rfl)

end ClockGrid
end
end IsingStability.Stopped
