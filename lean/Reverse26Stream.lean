import ArrivalLimit

/-! # Joint observation of raw time-ordered lists with two real endpoints -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


variable (S : Schedule d J h β)

def listTest (F : List (Point d) → Prop) :=
  ∀ n, MeasurableSet {v : Fin n → Point d | F (List.ofFn v)}

def reassemble {R : ℕ} (u v : Record d J h β R) (ω : Space d) :
    Fin (suffix u v).1 → Point d :=
  let w := suffix u v
  let z := clockProfile u.2.1
  fun i =>
    let k := shiftedKey z w.2.1 i
    (S.arrival k ω.1, latticeSite (w.2.1 i),sampler _ (clockBins_bounds d J h β) ω.2 k (w.2.2 i))

theorem reassemble_meas (hd : 0 < d) (u v : Record d J h β R) : Measurable (S.reassemble u v) := by
  refine Measurable.of_eval fun i => ?_
  let k := shiftedKey (clockProfile u.2.1) (suffix u v).2.1 i
  exact ((S.arrival_measurable hd k).comp measurable_fst).prodMk
    (measurable_const.prodMk ((redraw_measurable _ (clockBins_bounds d J h β)
      ((suffix u v).2.2 i)).comp ((measurable_pi_apply k).comp measurable_snd)))

theorem stream_reassemble (R : ℕ) (ω : Space d) (a b : Span) :
    S.stream ω R a b = List.ofFn (S.reassemble (S.cube R ω.1 a).1 (S.cube R ω.1 b).1 ω) := by
  rw [stream,timedWord,rawRings,realWord,List.map_ofFn]
  rfl

theorem stream_event (hd : 0 < d) (R : ℕ) (F : List (Point d) → Prop) (hf : listTest F) :
    MeasurableSet {p : (Span × Span) × Space d | F (S.stream p.2 R p.1.1 p.1.2)} := by
  let A (p : (Span × Span) × Space d) := (S.cube R p.2.1 p.1.1).1
  let B (p : (Span × Span) × Space d) := (S.cube R p.2.1 p.1.2).1
  have he : {p : (Span × Span) × Space d | F (S.stream p.2 R p.1.1 p.1.2)} =
      ⋃ u, ⋃ v, {p | A p = u} ∩ {p | B p = v} ∩
        {p | F (List.ofFn (S.reassemble u v p.2))} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,stream_reassemble]
    exact ⟨fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩,by rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro u
  apply MeasurableSet.iUnion
  intro v
  have ha : MeasurableSet {p | A p = u} :=
    (measurable_fst.fst.prodMk measurable_snd.fst) (S.cube_joint_event hd R fun w => w.1 = u)
  have hb : MeasurableSet {p | B p = v} :=
    (measurable_fst.snd.prodMk measurable_snd.fst) (S.cube_joint_event hd R fun w => w.1 = v)
  exact (ha.inter hb).inter (((S.reassemble_meas hd u v).comp measurable_snd) (hf _))

end Schedule
end ClockGrid
end
end IsingStability.Stopped
