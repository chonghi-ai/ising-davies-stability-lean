import RefreshNoise
import EventJoint

/-! # Read real marks and both spin histories on a single probability space -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockGrid ClockPast
variable {d R n : ℕ} {J h β : ℝ}

def siteArray (w : Record d J h β R) (n : ℕ) : Fin n → ClockCube d R :=
  if h : w.1 = n then h ▸ w.2.1 else fun _ => clockCentre d R

def markArray (w : Record d J h β R) (n : ℕ) (v : Tape d) : Fin n → Mark :=
  if h' : w.1 = n then h' ▸ readMarks (sampler _ (clockBins_bounds d J h β) v) w.2.1 w.2.2
  else fun _ => ⟨1,zero_lt_one,le_rfl⟩

theorem sites_exact (w : Record d J h β R) : siteArray w w.1 = w.2.1 := by
  simp [siteArray]

theorem marks_exact (w : Record d J h β R) (v : Tape d) :
    markArray w w.1 v = readMarks (sampler _ (clockBins_bounds d J h β) v) w.2.1 w.2.2 := by
  simp [markArray]

theorem markArray_measurable (w : Record d J h β R) (n : ℕ) : Measurable (markArray w n) := by
  by_cases he : w.1 = n
  · subst n
    simp_rw [show markArray w w.1 = _ from funext (marks_exact w)]
    exact raw_marks_measurable _ _ _ _
  unfold markArray
  simp only [dite_eq_right he]
  exact measurable_const

variable (S : Schedule d J h β) (hd : 0 < d) (R : ℕ) (x : Span)

include hd in
theorem shot_event (f : Shot d J h β R → Prop) :
    MeasurableSet {ω : Space d | f (S.cube R ω.1 x)} :=
  (measurable_const.prodMk measurable_fst) (S.cube_joint_event hd R f)

include hd in
theorem noise_event (F : Record d J h β R → Tape d → Prop)
    (hm : ∀ w, MeasurableSet {v | F w v}) :
    MeasurableSet {ω : Space d | F (S.cube R ω.1 x).1 ω.2} := by
  have he : {ω : Space d | F (S.cube R ω.1 x).1 ω.2} =
      ⋃ w, {ω : Space d | (S.cube R ω.1 x).1 = w} ∩ {ω | F w ω.2} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun w =>
    (shot_event S hd R x (fun z => z.1 = w)).inter (measurable_snd (hm w))

def observe : Observer (Space d) (ClockCube d R) where
  count ω := (S.cube R ω.1 x).1.1
  sites n ω := siteArray (S.cube R ω.1 x).1 n
  marks n ω := markArray (S.cube R ω.1 x).1 n ω.2
  ends ω := (S.cube R ω.1 x).2
  measurableCount n := shot_event S hd R x (fun z => z.1.1 = n)
  measurableSites n u := shot_event S hd R x (fun z => siteArray z.1 n = u)
  measurableMarks n _ he := noise_event S hd R x _ (fun w => markArray_measurable w n he)
  measurableEnds U := shot_event S hd R x (fun z => z.2 = U)

theorem observe_read (ω : Space d) :
    let X := observe S hd R x
    let w := (S.cube R ω.1 x).1
    X.count ω = w.1 ∧ X.sites (X.count ω) ω = w.2.1 ∧
      X.marks (X.count ω) ω = readMarks (sampler _ (clockBins_bounds d J h β) ω.2) w.2.1 w.2.2 ∧
      X.ends ω = (S.rawCube (sampler _ (clockBins_bounds d J h β) ω.2) R ω.1 x).2 :=
  ⟨rfl,sites_exact _,marks_exact _ _,rfl⟩

include hd in
theorem record_atom (hJ : 0 ≤ J) (hb : 0 ≤ β) (w : Record d J h β R) :
    seedLaw {t | (S.cube R t x).1 = w} = ENNReal.ofReal (clockRecordWeight _ x.val w) := by
  have hw := (S.heat_law hd hJ hb).words R x (fun a => a = w)
  refine hw.trans (congrArg ENNReal.ofReal ?_)
  unfold pushMass
  exact tsum_eq_single (f := fun z : {z // (z = w) = True} => clockRecordWeight _ x.val z.val)
    ⟨w,eq_true rfl⟩ fun a ha => (ha (Subtype.ext (of_eq_true a.property))).elim

end UniformMark
end
end IsingStability.Stopped


