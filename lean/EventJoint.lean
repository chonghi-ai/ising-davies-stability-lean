import EventPath

/-! # Joint measurability from right-local constancy at every real time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}


open ClockPast MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {J h β : ℝ}

/-- No topology on the observation space is needed. The event is tested on
rational times in each right neighbourhood. -/
theorem rightEvent_joint (E : Ω → Span → Prop)
    (hr : ∀ ω x, ∃ r : ℝ, x.val < r ∧
      ∀ y : Span, x.val ≤ y.val → y.val < r → (E ω y ↔ E ω x))
    (hm : ∀ q : Time, MeasurableSet {ω | E ω (asSpan q)}) :
    MeasurableSet {p : Span × Ω | E p.2 p.1} := by
  let A (q : Time) := {p : Span × Ω | p.1.val < stamp q}
  let B (q : Time) := {p : Span × Ω | E p.2 (asSpan q)}
  have ha (q : Time) : MeasurableSet (A q) :=
    measurableSet_lt (measurable_subtypeVal.comp measurable_fst) measurable_const
  have hb (q : Time) : MeasurableSet (B q) := measurable_snd (hm q)
  have eq : {p : Span × Ω | E p.2 p.1} =
      ⋂ q : Time, (A q)ᶜ ∪ (⋃ v : Time, ⋃ _ : stamp v < stamp q, A v ∩ B v) := by
    ext p
    obtain ⟨r,hx,h⟩ := hr p.2 p.1
    constructor
    · intro he
      refine Set.mem_iInter.mpr fun q => ?_
      by_cases hq : p.1.val < stamp q
      · obtain ⟨v,hv,hy⟩ := between_times p.1.property (lt_min hx hq)
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨v,(lt_min_iff.mp hy).2,hv,
          (h (asSpan v) hv.le (lt_min_iff.mp hy).1).mpr he⟩)
      exact Or.inl hq
    intro he
    obtain ⟨q,hq,hy⟩ := between_times p.1.property hx
    obtain ⟨v,hv,h₁,h₂⟩ := Set.mem_iUnion₂.mp ((Set.mem_iInter.mp he q).resolve_left
      (fun hq' => hq' hq))
    exact (h (asSpan v) (le_of_lt h₁) (hv.trans hy)).mp h₂
  rw [eq]
  exact MeasurableSet.iInter fun q => (ha q).compl.union
    (MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => (ha v).inter (hb v))

namespace Schedule
variable (S : Schedule d J h β)

theorem cube_joint_event (hd : 0 < d) (R : ℕ) (f : Shot d J h β R → Prop) :
    MeasurableSet {p : Span × Seed | f (S.cube R p.2 p.1)} := by
  apply rightEvent_joint (fun t x => f (S.cube R t x))
  · intro t x
    obtain ⟨r,hr,he⟩ := S.cube_right R t x
    exact ⟨r,hr,fun y hy hy' => by rw [he y hy hy']⟩
  intro q
  obtain ⟨l,hl,hx,h⟩ := S.cube_fdd hd R (fun _ : Unit => asSpan q)
  simpa using (h Prop (fun g => f (g ())) True).1

theorem cube_joint_atom (hd : 0 < d) (R : ℕ) (z : Shot d J h β R) :
    MeasurableSet {p : Span × Seed | S.cube R p.2 p.1 = z} :=
  S.cube_joint_event hd R (fun x => x = z)

theorem rawCube_joint (R : ℕ) (F : Ω → RingKey d → ↥(clockBins d J h β) → UniformMark.Mark)
    (t : Ω → Seed) (E : RealShot d R J h β → Prop)
    (hm : ∀ q : Time, MeasurableSet {ω | E (S.rawCube (F ω) R (t ω) (asSpan q))}) :
    MeasurableSet {p : Span × Ω | E (S.rawCube (F p.2) R (t p.2) p.1)} := by
  refine rightEvent_joint (fun ω x => E (S.rawCube (F ω) R (t ω) x)) ?_ hm
  intro ω x
  obtain ⟨r,hr,he⟩ := S.rawCube_right (F ω) R (t ω) x
  exact ⟨r,hr,fun y hy hy' => by rw [he y hy hy']⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

