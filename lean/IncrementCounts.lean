import IncrementMixed
import IncrementPoisson

/-! # The finite-window marked Poisson law in space and time -/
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

theorem ordered_disjoint (hd : 0 < d) (r : I → ℕ) (s : Finset I)
    (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s)
    (w : ∀ i, Record d J h β (r i)) :
    MeasurableSet {t | ∀ i ∈ s, S.rings (r i) (a i) (b i) t = w i} ∧
    seedLaw {t | ∀ i ∈ s, S.rings (r i) (a i) (b i) t = w i} =
      ∏ i ∈ s, ENNReal.ofReal (clockRecordWeight _ ((b i).val-(a i).val) (w i)) := by
  simpa only [pushMass_id,id_eq] using S.mixed_law hd r s hab hs (fun _ => id) w

theorem site_poisson (hd : 0 < d) (r : I → ℕ) (s : Finset I)
    (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s)
    (k : ∀ i, ClockCube d (r i) → ℕ) :
    MeasurableSet {t | ∀ i ∈ s, profile (S.rings (r i) (a i) (b i) t) = k i} ∧
    seedLaw {t | ∀ i ∈ s, profile (S.rings (r i) (a i) (b i) t) = k i} =
      ∏ i ∈ s, ENNReal.ofReal (∏ v, poissonWeight ((b i).val-(a i).val) (k i v)) := by
  simpa only [profile_weight _ (clockBins_bounds d J h β) (heatThresholds_one _)] using
    S.mixed_law hd r s hab hs (fun _ => profile) k

theorem total_poisson (hd : 0 < d) (r : I → ℕ) (s : Finset I)
    (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s) (k : I → ℕ) :
    MeasurableSet {t | ∀ i ∈ s, (S.rings (r i) (a i) (b i) t).1 = k i} ∧
    seedLaw {t | ∀ i ∈ s, (S.rings (r i) (a i) (b i) t).1 = k i} =
      ∏ i ∈ s, ENNReal.ofReal (poissonWeight
        ((Fintype.card (ClockCube d (r i)):ℝ)*((b i).val-(a i).val)) (k i)) := by
  obtain ⟨hm,he⟩ := S.mixed_law hd r s hab hs (fun _ w => w.1) k
  refine ⟨hm,he.trans (Finset.prod_congr rfl fun i _ => ?_)⟩
  have : Nonempty (ClockCube d (r i)) := ⟨clockCentre d (r i)⟩
  exact congrArg ENNReal.ofReal (length_weight _ (clockBins_bounds d J h β) (heatThresholds_one _) _ _)

end Schedule

end ClockGrid
end
end IsingStability.Stopped
