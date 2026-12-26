import Heat26Defs

/-! # Physical Harris conditions, stated entirely with the raw point measure and lattice spins -/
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

/-- Usual local rule. No enumerations, spin histories on boxes or extra random variables occur. -/
structure Harris (J h β : ℝ) (M : Measure (Point d)) (X : Span → Bool → Spin (Fin d → ℤ)) :
    Prop where
  start : ∀ c z, X origin c z = c
  hold : ∀ {a b : Span}, a ≤ b → ∀ z, (∀ y ∈ Set.Ioc a b, ∀ u, M {(y,z,u)} = 0) →
    ∀ c, X b c z = X a c z
  update : ∀ p : Point d, M {p} ≠ 0 →
    ∃ a : Span, a < p.1 ∧ ∀ y : Span, a ≤ y → y < p.1 →
      ∀ c, X p.1 c p.2.1 = decide (p.2.2.val ≤ latticeProb J h β p.2.1 (X y c))

theorem Good.harris (hg : S.Good ω) :
    Harris J h β (S.points ω) (S.latticeSpin ω.1) := by
  refine ⟨S.latticeSpin_initial hg.2.2.1.1,?_,?_⟩
  · intro a b hab z hz
    apply S.hold_by_count hab
    refine le_antisymm (S.localN_mono _ _ hab) (le_of_not_gt ?_)
    intro h
    let k : RingKey d := (z,S.localN ω.1 z a)
    have he := S.arrival_le (S.reached_nonempty hg.1 k)
    have ha : a < S.arrival k ω.1 := lt_of_not_ge fun hn => (lt_irrefl _) ((he a).mp hn)
    have hb : S.arrival k ω.1 ≤ b := (he b).mpr h
    exact (S.point_positive ω _).mpr ⟨k,rfl⟩ (hz _ ⟨ha,hb⟩ _)
  · intro p hp
    obtain ⟨k,rfl⟩ := (S.point_positive ω p).mp hp
    exact S.arrival_step hg.1 hg.2.1 hg.2.2.2 k

end Schedule

end ClockGrid
end
end IsingStability.Stopped
