import ClockSuffixFactor

/-! # Canonical three-interval observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} {J h β t u v y : ℝ} {q : CubeLaws d J h β}
    {a : CubePairLaws d J h β}

def CompatibleCubes.past (hq : CompatibleCubes d J h β t y q) : ClockPast d J h β where
  Atom R := ClockAtom (ClockCube d R) (clockBins d J h β)
  count _ := by infer_instance
  terminal := fun _ z => z.2
  clip := fun _ _ hRS => clipAtom _ (clockInclude d hRS)
  terminal_clip := fun _ _ _ _ => rfl
  clip_trans R S T hRS hST := by
    rw [clipAtom_trans]
    have e : (clockInclude d hRS).trans (clockInclude d hST) =
        clockInclude d (hRS.trans hST) := Function.Embedding.ext (clockInclude_trans hRS hST)
    rw [e]
  mass := fun R => clockJointMass _ (q R)
  nonneg := fun R z => (hq.1 R).1 _ _ _ _
  total := fun R => (hq.1 R).mass_one
  project R S hRS := by
    change clockJointMass _ (projectJoint _ (clockInclude d hRS) (q S)) = _
    rw [hq.2]

theorem CompatiblePairs.as_step (ha : CompatiblePairs d J h β u q a)
    (hq : CompatibleCubes d J h β t y q) :
    hq.past.Compatible u a := ha

def CompatiblePairs.past (ha : CompatiblePairs d J h β u q a)
    (hq : CompatibleCubes d J h β t y q) : ClockPast d J h β :=
  hq.past.extend (ha.as_step hq)

abbrev ClockTriple (A : Type) (s : Finset ℝ) := ClockPair A s × ClockAtom A s
abbrev CubeTripleLaws (d : ℕ) (J h β : ℝ) :=
  ∀ R, ClockTriple (ClockCube d R) (clockBins d J h β) → ℝ

def clipClockTriple {A B : Type} (s : Finset ℝ) (e : A ↪ B) :
    ClockTriple B s → ClockTriple A s :=
  Prod.map (clipClockPair s e) (clipAtom s e)

def CompatibleTriples (d : ℕ) (J h β v : ℝ) (a : CubePairLaws d J h β)
    (b : CubeTripleLaws d J h β) : Prop :=
  (∀ R, ClockSuffixLaw (clockBins d J h β) (torusProb J h β)
    (torusDepth (clockCentre d R)) (R+1)
    (fun z : ClockPair (ClockCube d R) (clockBins d J h β) => z.2.2) v (a R) (b R)) ∧
    ∀ R S (hRS : R ≤ S), pushMass (clipClockTriple _ (clockInclude d hRS)) (b S) = b R

variable {b : CubeTripleLaws d J h β}

theorem CompatibleTriples.as_step (hb : CompatibleTriples d J h β v a b)
    (hq : CompatibleCubes d J h β t y q) (ha : CompatiblePairs d J h β u q a) :
    (ha.past hq).Compatible v b := hb

theorem compatible_triples_unique (hd : 0 < d) (hv : 0 ≤ v)
    (hq : CompatibleCubes d J h β t y q) (ha : CompatiblePairs d J h β u q a) :
    ∃! b, CompatibleTriples d J h β v a b :=
  (ha.past hq).unique_step hd hv

theorem CompatibleTriples.first (hb : CompatibleTriples d J h β v a b)
    (hv : 0 ≤ v) (R : ℕ) : pushMass Prod.fst (b R) = a R := by
  have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
  exact (hb.1 R).first (clockRecordWeight_one _ _ (clockBins_bounds d J h β) (heatThresholds_one _) hv)

end
end IsingStability.Stopped

