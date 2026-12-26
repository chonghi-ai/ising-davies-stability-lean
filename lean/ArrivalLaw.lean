import ArrivalObservation

/-! # The law of the full marked point measure together with both spin paths -/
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

namespace Observation
open Schedule
local notation "B" => clockBins d J h β

theorem eventN (k : RingKey d) (x : Span) :
    MeasurableSet {p : Observation d J h β | k.2 < p.plan.localN p.data.1 k.1 x} :=
  one_read (innerRadius k.1) x (fun w => k.2 < clockProfile w.1.2.1 (innerSite k.1))

theorem time_measurable (k : RingKey d) : Measurable (fun p : Observation d J h β => p.plan.arrival k p.data.1) := by
  have hn : MeasurableSet {t : Observation d J h β | (t.plan.reached k t.data.1).Nonempty} := by
    have eq : {t : Observation d J h β | (t.plan.reached k t.data.1).Nonempty} =
        ⋃ i, {t : Observation d J h β | k.2 < t.plan.localN t.data.1 k.1 (horizon i)} := by
      ext t
      constructor
      · rintro ⟨_,y,rfl,h⟩
        obtain ⟨i,hi⟩ := exists_nat_gt y.val
        exact Set.mem_iUnion.mpr ⟨i,h.trans_le (t.plan.localN_mono t.data.1 k.1
          (show y ≤ horizon i from hi.le))⟩
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨_,horizon i,rfl,hi⟩
    rw [eq]
    exact MeasurableSet.iUnion fun _ => eventN k _
  let _ : OrderTopology Span := inferInstanceAs (OrderTopology (Set.Ici (0:ℝ)))
  apply measurable_of_Iic
  intro x
  have eq : (fun p : Observation d J h β => p.plan.arrival k p.data.1) ⁻¹' Set.Iic x =
      {t : Observation d J h β | (t.plan.reached k t.data.1).Nonempty}ᶜ ∪ {t : Observation d J h β | k.2 < t.plan.localN t.data.1 k.1 x} := by
    ext t
    change t.plan.arrival k t.data.1 ≤ x ↔ ¬(t.plan.reached k t.data.1).Nonempty ∨ _
    by_cases ht : (t.plan.reached k t.data.1).Nonempty
    · simpa [ht] using t.plan.arrival_le ht x
    simp only [ht,not_false_eq_true,true_or,iff_true]
    change sInf (t.plan.reached k t.data.1) ≤ x.val
    rw [Set.not_nonempty_iff_eq_empty.mp ht,Real.sInf_empty]
    exact x.property
  rw [eq]
  exact hn.compl.union (eventN k x)

theorem cell_event (k : RingKey d) (m : ↥B) :
    MeasurableSet {t : Observation d J h β | t.plan.HasCell k t.data.1 m} := by
  simp only [HasCell,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun x => ?_
  exact one_read U (horizon n) fun w => (x,k,m,blind k m) ∈ realWord blind 0 w.1

theorem chosen_event (k : RingKey d) (m : ↥B) :
    MeasurableSet {t : Observation d J h β | t.plan.chosenCell k t.data.1 = m} := by
  classical
  have he : MeasurableSet {t : Observation d J h β | ∃ u, t.plan.HasCell k t.data.1 u} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (cell_event k)
  have eq : {t : Observation d J h β | t.plan.chosenCell k t.data.1 = m} = {t : Observation d J h β | t.plan.HasCell k t.data.1 m} ∪
      ({t : Observation d J h β | ∃ u, t.plan.HasCell k t.data.1 u}ᶜ ∩ { _t : Observation d J h β | (⟨1,heatThresholds_one _⟩ : ↥B) = m}) := by
    ext t
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_ofPred_eq]
    by_cases h : ∃ u, t.plan.HasCell k t.data.1 u
    · simp only [h,not_true_eq_false,false_and,or_false]
      exact ⟨fun e => e ▸ (show t.plan.HasCell k t.data.1 (t.plan.chosenCell k t.data.1) by
        rw [chosenCell,dite_eq_left h]; exact h.choose_spec),t.plan.chosenCell_eq⟩
    have hn : ¬ t.plan.HasCell k t.data.1 m := fun hm => h ⟨m,hm⟩
    simp [chosenCell,h,hn]
  rw [eq]
  exact (cell_event _ _).union (he.compl.inter (MeasurableSet.const _))


theorem value_measurable (k : RingKey d) :
    Measurable (fun p : Observation d J h β => p.plan.markAt k p.data) := by
  intro E hE
  let D (m : ↥B) := {p : Observation d J h β | p.plan.chosenCell k p.data.1 = m} ∩
    {p | redraw _ (clockBins_bounds d J h β) m (p.data.2 k) ∈ E}
  have he : (fun p : Observation d J h β => p.plan.markAt k p.data) ⁻¹' E = ⋃ m, D m := by
    ext p
    simp [D,markAt,sampler]
  rw [he]
  exact MeasurableSet.iUnion fun m => (chosen_event k m).inter
    (((redraw_measurable _ (clockBins_bounds d J h β) m).comp
      ((measurable_pi_apply k).comp tape)) hE)

abbrev Readout (d : ℕ) :=
  Measure (Point d) × (Span → Bool → (Fin d → ℤ) → Bool)

def readout (p : Observation d J h β) : Readout d :=
  (p.plan.points p.data,p.plan.latticeSpin p.data.1)

theorem readout_measurable : Measurable (readout (d:=d) (J:=J) (h:=h) (β:=β)) := by
  have hm (k : RingKey d) : Measurable (fun p : Observation d J h β => p.plan.pointAt k p.data) :=
    (time_measurable k).prodMk (measurable_const.prodMk (value_measurable k))
  apply Measurable.prodMk
  · apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [points,Measure.sum_apply _ hE]
    exact Measurable.tsum fun k => (Measure.measurable_coe hE).comp
      (Measure.measurable_dirac.comp (hm k))
  · refine Measurable.of_eval fun x => Measurable.of_eval fun c => Measurable.of_eval fun z => ?_
    intro E _
    exact one_read (innerRadius z) x fun w => w.2 c (innerSite z) ∈ E

end Observation

namespace Schedule
open Observation

def jointPath (S : Schedule d J h β) : Space d → Readout d :=
  readout ∘ pack S

theorem jointPath_measurable (S : Schedule d J h β) (hd : 0 < d) :
    Measurable S.jointPath := by
  unfold jointPath
  exact readout_measurable.comp (pack_measurable S hd)

theorem jointPath_law (S T : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    (common d).map S.jointPath = (common d).map T.jointPath := by
  change (common d).map (readout ∘ pack S) = (common d).map (readout ∘ pack T)
  rw [← Measure.map_map readout_measurable (pack_measurable S hd),
    ← Measure.map_map readout_measurable (pack_measurable T hd),pack_eq S T hd hJ hb]

theorem points_law (S T : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    (common d).map S.points = (common d).map T.points := by
  change (common d).map (Prod.fst ∘ S.jointPath) = (common d).map (Prod.fst ∘ T.jointPath)
  rw [← Measure.map_map measurable_fst (S.jointPath_measurable hd),
    ← Measure.map_map measurable_fst (T.jointPath_measurable hd),S.jointPath_law T hd hJ hb]

end Schedule

end ClockGrid
end
end IsingStability.Stopped


