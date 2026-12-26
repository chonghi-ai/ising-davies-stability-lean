import IncrementBad

/-! # A clock-only exceptional event controls every legal spin readout -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {U : ℕ}

def reach (hRU : R ≤ U) (w : Record d J h β U) : Prop :=
  ambiguous (clockBins d J h β) (clockInclude d hRU) (torusProb J h β)
    (torusDepth (clockCentre d U)) (U+1) w

def followsHeat (z : Shot d J h β U) : Prop :=
  localHistory _ (torusProb J h β) (torusDepth (clockCentre d U)) (U+1) (clockEncode _ z.1.2) z.2

def predict (hRU : R ≤ U) (w : Record d J h β U) : Shot d J h β R :=
  clipAtom _ (clockInclude d hRU) ⟨w,periodicEnds _ (torusProb J h β) (clockEncode _ w.2)⟩

theorem predict_correct (hRU : R ≤ U) {z : Shot d J h β U} (hz : followsHeat z)
    (hc : ¬reach hRU z.1) : clipAtom _ (clockInclude d hRU) z = predict hRU z.1 := by
  exact Sigma.ext rfl (heq_of_eq (clock_unexposed _ (clockInclude d hRU) (torusProb J h β)
    (torusDepth (clockCentre d U)) (U+1) (clockEncode _ z.1.2) hc z.2 hz))

theorem reach_bound (hd : 0 < d) (J h β : ℝ) (hRU : R ≤ U) (m : ℕ) (hm : 1 ≤ m)
    (hbuf : d*(R+1)+m ≤ U+1) (x : Span) :
    pushMass (reach hRU) (clockRecordWeight (clockBins d J h β) x.val) True ≤
      clockTail d R m x.val := by
  have : Nonempty (ClockCube d U) := ⟨clockCentre d U⟩
  have ht := clockRecordWeight_one _ (ClockCube d U) (clockBins_bounds d J h β)
    (heatThresholds_one _) x.property
  have he : HasSum (fun w : Record d J h β U =>
      clockRecordWeight _ x.val w * eventFlag (reach hRU w))
      (pushMass (reach hRU) (clockRecordWeight (clockBins d J h β) x.val) True) := by
    apply (pushMass_indicator (reach hRU) _ ht.summable True).congr_fun
    intro w
    by_cases hw : reach hRU w <;> simp [eventFlag,hw]
  rw [← he.tsum_eq,clockTail,← torusSite_card d (2*R+3)]
  refine ambiguous_bound _ _ _ _ _ (clockBins_bounds d J h β) (heatThresholds_one _)
    torusNbr (2*d) (by positivity) (fun i => (torusNbr_card (by omega) i).le)
    (torusDepth_step _) ?_ m hm ?_ x.val x.property
  · intro i σ τ ha
    have hs : (∑ j ∈ torusNbr i, spinSign (σ j)) = ∑ j ∈ torusNbr i, spinSign (τ j) :=
      Finset.sum_congr rfl fun j hj => congrArg spinSign (ha j hj)
    simp only [torusProb,graphField,hs]
  · intro i
    exact (Nat.add_le_add_right (clockInclude_depth_bound hRU i) m).trans hbuf

end ClockGrid
end
end IsingStability.Stopped
