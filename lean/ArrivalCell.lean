import ArrivalTime
import ArrivalTag

/-! # Recover the finite bin and its continuous mark at a global arrival key -/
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

local notation "B" => clockBins d J h β

def blind (_ : RingKey d) (_ : ↥B) : Mark := ⟨1,zero_lt_one,le_rfl⟩

def HasCell (k : RingKey d) (t : Seed) (m : ↥B) :=
  ∃ (U n : ℕ) (x : ClockCube d U),
    (x,k,m,blind k m) ∈ (S.rawCube blind U t (horizon n)).1

theorem see_later {x : ClockCube d R} {k : RingKey d} {m : ↥B} {a b : Span} {t : Seed}
    (hr : R ≤ U) (hab : a ≤ b)
    (hp : (x,k,m,blind k m) ∈ (S.rawCube blind R t a).1) :
    ∃ y, (y,k,m,blind k m) ∈ (S.rawCube blind U t b).1 := by
  rw [S.rawCube_clip blind hr] at hp
  obtain ⟨y,hy⟩ := retained_tag hp
  rw [← S.rawRings_prefix blind U hab]
  exact ⟨y,List.mem_append_left _ hy⟩

theorem cell_single {k : RingKey d} {t : Seed} {m m' : ↥B}
    (hm : S.HasCell k t m) (hm' : S.HasCell k t m') : m = m' := by
  obtain ⟨R,n,x,hx⟩ := hm
  obtain ⟨U,l,y,hy⟩ := hm'
  obtain ⟨_,hu⟩ := S.see_later (le_max_left R U) (le_max_left (horizon n) (horizon l)) hx
  obtain ⟨_,hv⟩ := S.see_later (le_max_right R U) (le_max_right (horizon n) (horizon l)) hy
  exact (tag_unique blind hu hv).1

open scoped Classical in
def chosenCell (k : RingKey d) (t : Seed) : ↥B :=
  if he : ∃ m, S.HasCell k t m then he.choose else ⟨1,heatThresholds_one _⟩

theorem chosenCell_eq {k : RingKey d} {t : Seed} {m : ↥B} (hm : S.HasCell k t m) :
    S.chosenCell k t = m := by
  rw [chosenCell,dite_eq_left (show ∃ u, S.HasCell k t u from ⟨m,hm⟩)]
  exact S.cell_single (Exists.choose_spec _) hm

theorem cell_event (hd : 0 < d) (k : RingKey d) (m : ↥B) :
    MeasurableSet {t | S.HasCell k t m} := by
  simp only [HasCell,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun x => ?_
  exact (measurable_const (a := horizon n) |>.prodMk measurable_id)
    (S.cube_joint_event hd U fun w => (x,k,m,blind k m) ∈ realWord blind 0 w.1)

theorem chosen_event (hd : 0 < d) (k : RingKey d) (m : ↥B) :
    MeasurableSet {t | S.chosenCell k t = m} := by
  classical
  have he : MeasurableSet {t | ∃ u, S.HasCell k t u} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (S.cell_event hd k)
  have eq : {t | S.chosenCell k t = m} = {t | S.HasCell k t m} ∪
      ({t | ∃ u, S.HasCell k t u}ᶜ ∩ { _t : Seed | (⟨1,heatThresholds_one _⟩ : ↥B) = m}) := by
    ext t
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_ofPred_eq]
    by_cases h : ∃ u, S.HasCell k t u
    · simp only [h,not_true_eq_false,false_and,or_false]
      exact ⟨fun e => e ▸ (show S.HasCell k t (S.chosenCell k t) by
        rw [chosenCell,dite_eq_left h]; exact h.choose_spec),S.chosenCell_eq⟩
    have hn : ¬ S.HasCell k t m := fun hm => h ⟨m,hm⟩
    simp [chosenCell,h,hn]
  rw [eq]
  exact (S.cell_event hd _ _).union (he.compl.inter (MeasurableSet.const _))

def markAt (k : RingKey d) (ω : Space d) : Mark :=
  sampler _ (clockBins_bounds d J h β) ω.2 k (S.chosenCell k ω.1)

theorem markAt_measurable (hd : 0 < d) (k : RingKey d) : Measurable (S.markAt k) := by
  intro E hE
  let D (m : ↥B) := {t | S.chosenCell k t = m} ×ˢ
    {v : Tape d | redraw _ (clockBins_bounds d J h β) m (v k) ∈ E}
  have he : S.markAt k ⁻¹' E = ⋃ m, D m := by
    ext ω
    simp [D,markAt,sampler]
  rw [he]
  exact MeasurableSet.iUnion fun m => (S.chosen_event hd k m).prod
    (((redraw_measurable _ (clockBins_bounds d J h β) m).comp (measurable_pi_apply k)) hE)

end Schedule

end ClockGrid
end
end IsingStability.Stopped


