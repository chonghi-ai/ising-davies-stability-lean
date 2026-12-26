import ClockMeasureSeed

/-! # Exact Lebesgue fibres of finite observations of a tower -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


namespace Tower
variable (T : Tower) (n : ℕ)

theorem draw_cell (x : T.A n) :
    MeasurableSet {t | T.draw n t = x} ∧
    seedLaw {t | T.draw n t = x} = ENNReal.ofReal (T.wt n x) := by
  obtain ⟨a,ha,hb,he⟩ := T.uniform n x
  have h : {t | T.draw n t = x} = (Subtype.val : Seed → ℝ) ⁻¹' Set.Ico a (a+T.wt n x) :=
    Set.ext he
  rw [h,seed_apply,Set.image_preimage_eq_of_subset]
  · rw [Real.volume_Ico,add_sub_cancel_left]
    exact ⟨measurableSet_Ico.preimage measurable_subtypeVal,rfl⟩
  rw [Subtype.range_val]
  exact Set.Ico_subset_Ico ha hb

theorem fibre {Y : Type} (f : T.A n → Y) (y : Y) :
    MeasurableSet {t | f (T.draw n t) = y} ∧
    seedLaw {t | f (T.draw n t) = y} = ENNReal.ofReal (pushMass f (T.wt n) y) := by
  let _ := T.count n
  let A := {x // f x = y}
  let E (x : A) := {t | T.draw n t = x.val}
  have he : {t | f (T.draw n t) = y} = ⋃ x : A, E x := by
    ext t
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩
    intro h
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
    exact (congrArg f hx).trans x.property
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hi hj => hij (Subtype.ext (Eq.trans (Eq.symm hi) hj))
  have hm (x : A) : MeasurableSet (E x) := (T.draw_cell n _).1
  rw [he,measure_iUnion hd hm,pushMass,ENNReal.ofReal_tsum_of_nonneg
    (f := fun x : {x // f x = y} => T.wt n x.val) (fun x => T.pos n x.val)
    ((T.total n).summable.subtype (fun x => f x = y))]
  exact ⟨MeasurableSet.iUnion hm,tsum_congr fun x => (T.draw_cell n x.val).2⟩

theorem observable {Y : Type} [MeasurableSpace Y] (f : T.A n → Y) :
    Measurable (fun t => f (T.draw n t)) := by
  intro A _
  exact (T.fibre n (fun x => f x ∈ A) True).1.congr (by ext; simp)

end Tower

end ClockGrid
end
end IsingStability.Stopped
