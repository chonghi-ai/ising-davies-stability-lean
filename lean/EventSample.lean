import EventJoint
import RefreshNoise
import AuditClockComplete

/-! # Joint time and sample measurability for raw finite observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}

open ClockPast UniformMark MeasureTheory
open scoped ENNReal
variable {J h β : ℝ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} {r : I → ℕ}

abbrev Readings (d : ℕ) (J h β : ℝ) (r : I → ℕ) := ∀ i, Shot d J h β (r i)
abbrev RawData (z : Readings d J h β r) := ∀ i, Fin (z i).1.1 → Mark
abbrev RawTest (d : ℕ) (J h β : ℝ) (r : I → ℕ) := ∀ z : Readings d J h β r, Set (RawData z)

/-- A single tape is read at all coordinates, including repeated observations. -/
def fill (z : Readings d J h β r) (v : Tape d) : RawData z :=
  fun i => readMarks (sampler _ (clockBins_bounds d J h β) v) (z i).1.2.1 (z i).1.2.2

theorem fill_measurable (z : Readings d J h β r) : Measurable (fill z) :=
  Measurable.of_eval fun i => raw_marks_measurable _ (clockBins_bounds d J h β)
    (z i).1.2.1 (z i).1.2.2

def readings (P : Paths Ω d J h β) (r : I → ℕ) (x : I → Span) (ω : Ω) :
    Readings d J h β r := fun i => P (r i) ω (x i)

def rawEvent (P : Paths Ω d J h β) (x : I → Span) (E : RawTest d J h β r) : Set (Ω × Tape d) :=
  {ω | fill (readings P r x ω.1) ω.2 ∈ E (readings P r x ω.1)}

namespace Schedule

variable (S : Schedule d J h β)

theorem rawCube_fill (r : I → ℕ) (x : I → Span) (ω : Space d) (i : I) :
    let z := readings S.cube r x ω.1
    (S.rawCube (sampler _ (clockBins_bounds d J h β) ω.2) (r i) ω.1 (x i)).1 =
      List.ofFn (fun j => ((z i).1.2.1 j,ringKey (z i).1.2.1 j,(z i).1.2.2 j,fill z ω.2 i j)) :=
  S.rawCube_read _ _ _ _

variable [Fintype I]

theorem rawEvent_joint (hd : 0 < d) (E : RawTest d J h β r) (hE : ∀ z, MeasurableSet (E z)) :
    MeasurableSet {p : (I → Span) × Space d | p.2 ∈ rawEvent S.cube p.1 E} := by
  let A (z : Readings d J h β r) :=
    {p : (I → Span) × Space d | readings S.cube r p.1 p.2.1 = z}
  have ha (z) : MeasurableSet (A z) := by
    have eq : A z = ⋂ i, {p : (I → Span) × Space d | S.cube (r i) p.2.1 (p.1 i) = z i} := by
      ext p
      simp [A,readings,funext_iff]
    rw [eq]
    refine MeasurableSet.iInter fun i => ?_
    have hpr : Measurable (fun p : (I → Span) × Space d => (p.1 i,p.2.1)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    exact hpr (S.cube_joint_atom hd (r i) (z i))
  let B (z : Readings d J h β r) :=
    {p : (I → Span) × Space d | fill z p.2.2 ∈ E z}
  have hb (z) : MeasurableSet (B z) :=
    ((fill_measurable z).comp (measurable_snd.comp measurable_snd)) (hE z)
  have eq : {p : (I → Span) × Space d | p.2 ∈ rawEvent S.cube p.1 E} = ⋃ z, A z ∩ B z := by
    ext p
    constructor
    · exact fun hp => Set.mem_iUnion.mpr ⟨_,rfl,hp⟩
    intro hp
    obtain ⟨z,hz,h⟩ := Set.mem_iUnion.mp hp
    change readings S.cube r p.1 p.2.1 = z at hz
    subst z
    exact h
  rw [eq]
  exact MeasurableSet.iUnion fun z => (ha z).inter (hb z)

theorem rawEvent_measurable (hd : 0 < d) (x : I → Span) (E : RawTest d J h β r)
    (hE : ∀ z, MeasurableSet (E z)) :
    MeasurableSet (rawEvent S.cube x E) :=
  (measurable_const (a := x) |>.prodMk measurable_id) (S.rawEvent_joint hd E hE)

end Schedule

end ClockGrid
end
end IsingStability.Stopped

