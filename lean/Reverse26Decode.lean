import Reverse26Select
import Reverse26Stream
import Heat26Unique

/-! # Measurable inversion of the counting measure without auxiliary randomness -/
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

variable (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

theorem decoder_event {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
    (H : V → Space d → Prop) (hm : MeasurableSet {p : V × Space d | H p.1 p.2})
    (he : ∀ v x y, S.Good x → S.Good y → S.points x = S.points y → (H v x ↔ H v y)) :
    MeasurableSet {p : V × Measure (Point d) | H p.1 (S.selectData hd hJ hb p.2)} := by
  have hr := (S.representative hd hJ hb).read ((code_measurable d).comp
    (S.points_measurable hd)) H hm (fun v x y hx hy h => he v x y hx.1 hy.1 (code_inj hx.2 h))
  exact (measurable_fst.prodMk ((code_measurable d).comp measurable_snd)) hr

def ordered (M : Measure (Point d)) (R : ℕ) (a b : Span) :=
  S.stream (S.selectData hd hJ hb M) R (min a b) b

def prefixes : Prefixes (Measure (Point d)) d J h β :=
  fun R M x => (S.cube R (S.selectData hd hJ hb M).1 x).1

set_option maxHeartbeats 650000 in
theorem ordered_event (R : ℕ) (F : List (Point d) → Prop) (hf : listTest F) :
    MeasurableSet {p : (Span × Span) × Measure (Point d) |
      F (S.ordered hd hJ hb p.2 R p.1.1 p.1.2)} := by
  unfold ordered
  refine S.decoder_event (V := Span × Span) hd hJ hb (fun v ω => F (S.stream ω R (min v.1 v.2) v.2)) ?_ ?_
  · let _ : OrderTopology Span := inferInstanceAs (OrderTopology (Set.Ici (0:ℝ)))
    exact (((measurable_fst.fst.min measurable_fst.snd).prodMk
      measurable_fst.snd).prodMk measurable_snd) (S.stream_event hd R F hf)
  intro v x y hx hy h
  rw [(S.same_points hx hy h).1 R _ _ (min_le_right _ _)]

theorem prefixes_event (R : ℕ) (F : Record d J h β R → Prop) :
    MeasurableSet {p : Span × Measure (Point d) | F (S.prefixes hd hJ hb R p.2 p.1)} := by
  refine S.decoder_event hd hJ hb (fun x ω => F (S.cube R ω.1 x).1) ?_ ?_
  · exact (measurable_fst.prodMk measurable_snd.fst) (S.cube_joint_event hd R fun w => F w.1)
  intro v x y hx hy h
  rw [(S.same_points hx hy h).2.1]

end Schedule
end ClockGrid
end
end IsingStability.Stopped
