import IncrementIndependent

/-! # Mixed spatial windows and arbitrary readouts of disjoint marked increments -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


namespace Schedule
variable (S : Schedule d J h β) {I : Type} {a b : I → Span}

theorem mixed_events (hd : 0 < d) (r : I → ℕ) (s : Finset I)
    (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s)
    (E : ∀ i, Record d J h β (r i) → Prop) :
    seedLaw {t | ∀ i ∈ s, E i (S.rings (r i) (a i) (b i) t)} =
      ∏ i ∈ s, seedLaw {t | E i (S.rings (r i) (a i) (b i) t)} := by
  classical
  let U := s.sup r
  let G (i : I) (w : Record d J h β U) :=
    if hi : r i ≤ U then E i (clockClip _ (clockInclude d hi) w) else True
  have he (i : I) (hi : i ∈ s) (t : Seed) :
      G i (S.rings U (a i) (b i) t) = E i (S.rings (r i) (a i) (b i) t) := by
    have hr : r i ≤ U := Finset.le_sup hi
    simp only [G,dite_eq_left hr,S.rings_clip hr (hab i hi)]
  have hh := S.disjoint_events hd U G s hab hs
  have hu : {t | ∀ i ∈ s, G i (S.rings U (a i) (b i) t)} =
      {t | ∀ i ∈ s, E i (S.rings (r i) (a i) (b i) t)} := by
    ext t
    exact forall_congr' fun i => forall_congr' fun hi => (he i hi t).to_iff
  rw [← hu,hh]
  exact Finset.prod_congr rfl fun i hi => by simp_rw [he i hi]

theorem mixed_law (hd : 0 < d) (r : I → ℕ) (s : Finset I)
    (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s)
    {Y : I → Type} (g : ∀ i, Record d J h β (r i) → Y i) (v : ∀ i, Y i) :
    MeasurableSet {t | ∀ i ∈ s, g i (S.rings (r i) (a i) (b i) t) = v i} ∧
    seedLaw {t | ∀ i ∈ s, g i (S.rings (r i) (a i) (b i) t) = v i} =
      ∏ i ∈ s, ENNReal.ofReal (pushMass (g i) (clockRecordWeight _ ((b i).val-(a i).val)) (v i)) := by
  constructor
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.biInter s.countable_toSet
      fun i hi => (S.segment_map hd _ (hab i hi) (g i) (v i)).1
  exact (S.mixed_events hd r s hab hs (fun i w => g i w = v i)).trans
    (Finset.prod_congr rfl fun i hi => (S.segment_map hd _ (hab i hi) (g i) (v i)).2)

end Schedule

end ClockGrid
end
end IsingStability.Stopped
