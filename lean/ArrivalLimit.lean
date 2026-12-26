import ArrivalUnions

/-! # Internal Harris realization and the UniformMark.disagreement at the origin -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I]

namespace Schedule
variable (S : Schedule d J h β)

def RegularPoints (ω : Space d) :=
  S.Good ω ∧ Function.Injective (fun k => S.arrival k ω.1) ∧
    (∀ k, origin < S.arrival k ω.1) ∧
    (∀ z, StrictMono (fun n => S.arrival (z,n) ω.1) ∧
      Tendsto (fun n => S.arrival (z,n) ω.1) atTop atTop) ∧
    (∀ (A : Finset (Fin d → ℤ)) (b : Span), {k | S.arrival k ω.1 ≤ b ∧ k.1 ∈ A}.Finite) ∧
    (∀ R a b, a ≤ b → ∃! l, ReadsPoints (S.points ω) R a b l) ∧
    ReadsHeat (S.points ω) S.cube ω.1

theorem regular_points_ae (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∀ᵐ ω ∂common d, S.RegularPoints ω := by
  filter_upwards [S.good_ae hd hJ hb] with ω hg
  refine ⟨hg,S.arrival_injective hg.1 hg.2.1,S.arrival_pos hg.1 hg.2.1,
    S.arrival_rank hg,S.local_finite hg.1 hg.2.1,?_,S.reads_self hg⟩
  intro R a b hab
  exact ⟨S.stream ω R a b,(S.stream_unique hg.1 hg.2.1 R hab _).mpr rfl,
    fun l => (S.stream_unique hg.1 hg.2.1 R hab l).mp⟩

theorem no_arrival_hold {ω : Space d} (hg : S.Good ω) (z : Fin d → ℤ) {a b : Span}
    (hab : a ≤ b) (hn : ∀ n, S.arrival (z,n) ω.1 ∉ Set.Ioc a b) (c : Bool) :
    S.latticeSpin ω.1 b c z = S.latticeSpin ω.1 a c z := by
  apply S.hold_by_count hab z _ c
  refine le_antisymm (S.localN_mono _ _ hab) (le_of_not_gt ?_)
  intro hh
  let n := S.localN ω.1 z a
  have he (x : Span) := S.arrival_le (S.reached_nonempty hg.1 (z,n)) x
  exact hn n ⟨lt_of_not_ge fun h => Nat.lt_irrefl n ((he a).mp h), (he b).mpr hh⟩

def originDisagreement (t : ℝ) : ℝ := S.latticeGap ⟨max t 0,le_max_right _ _⟩

theorem originDisagreement_eq (t : ℝ) :
    S.originDisagreement t = UniformMark.disagreement (common d) (centre S) t := by
  rw [originDisagreement,latticeGap_centre]
  simp only [UniformMark.disagreement,centre,max_assoc,max_self]

theorem cor62_lattice (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (κ : ℝ) (hk : 0 ≤ κ) :
    (GapRelaxation S.originDisagreement ↔ StableForAllBudgets d J h β κ) ∧
    (GapRelaxation S.originDisagreement ↔ FixedRangeMixing d J h β κ) := by
  rw [funext S.originDisagreement_eq]
  exact cor62_common S hd hJ hb κ hk

theorem harris_exists (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∃ T : Schedule d J h β, Measurable T.points ∧
      (∀ᵐ ω ∂common d, T.RegularPoints ω) ∧
      (∀ x : Span, T.latticeGap x = uInfinity d J h β x.val) ∧
      (∀ U : Schedule d J h β, (common d).map T.jointPath = (common d).map U.jointPath) ∧
      ∀ κ : ℝ, 0 ≤ κ → (GapRelaxation T.originDisagreement ↔ StableForAllBudgets d J h β κ) := by
  obtain ⟨T⟩ := schedules hd J h β
  exact ⟨T,T.points_measurable hd,T.regular_points_ae hd hJ hb,
    fun x => (T.lemma61_lattice hd hJ hb x 1 le_rfl 5 le_rfl).1,
    fun U => T.jointPath_law U hd hJ hb,fun κ hk => (T.cor62_lattice hd hJ hb κ hk).1⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped


