import IncrementCounts
import UniformMarkBins

/-! # A single Lebesgue seed for disjoint words with the continuous-mark product formula -/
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

theorem marked_intervals (hd : 0 < d) (r : I → ℕ) (s : Finset I)
    (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s)
    (w : ∀ i, Record d J h β (r i)) :
    seedLaw {t | ∀ i ∈ s, S.rings (r i) (a i) (b i) t = w i} =
      ∏ i ∈ s, (ENNReal.ofReal (orderedClockMass (ClockCube d (r i))
        ((b i).val-(a i).val) (w i).1) *
          UniformMark.law (w i).1 {v | UniformMark.bins (clockBins d J h β)
            (heatThresholds_one _) v = (w i).2.2}) := by
  rw [(S.ordered_disjoint hd r s hab hs w).2]
  exact Finset.prod_congr rfl fun i hi => (UniformMark.record _ (heatThresholds_one _)
    (clockBins_bounds d J h β) _ (sub_nonneg.mpr (hab i hi)) (w i)).symm

end Schedule

end ClockGrid
end
end IsingStability.Stopped
