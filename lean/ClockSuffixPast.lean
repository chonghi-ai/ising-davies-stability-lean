import ClockSuffixLimit

/-! # Recorded pasts with consistent spatial restrictions -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} {J h β u : ℝ}

structure ClockPast (d : ℕ) (J h β : ℝ) where
  Atom : ℕ → Type
  count : ∀ R, Countable (Atom R)
  terminal : ∀ R, Atom R → Bool → Spin (ClockCube d R)
  clip : ∀ R S, R ≤ S → Atom S → Atom R
  terminal_clip : ∀ R S (hRS : R ≤ S) z, terminal R (clip R S hRS z) =
    fun b => terminal S z b ∘ clockInclude d hRS
  clip_trans : ∀ R S T (hRS : R ≤ S) (hST : S ≤ T),
    clip R S hRS ∘ clip S T hST = clip R T (hRS.trans hST)
  mass : ∀ R, Atom R → ℝ
  nonneg : ∀ R, 0 ≤ mass R
  total : ∀ R, HasSum (mass R) 1
  project : ∀ R S (hRS : R ≤ S), pushMass (clip R S hRS) (mass S) = mass R

namespace ClockPast
variable (H : ClockPast d J h β)
abbrev Next (R : ℕ) := H.Atom R × ClockAtom (ClockCube d R) (clockBins d J h β)
abbrev Laws := ∀ R, H.Next R → ℝ
abbrev nextClip (R S : ℕ) (hRS : R ≤ S) : H.Next S → H.Next R :=
  Prod.map (H.clip R S hRS) (clipAtom _ (clockInclude d hRS))

abbrev Step (u : ℝ) (R : ℕ) (P : H.Next R → ℝ) : Prop :=
  ClockSuffixLaw (clockBins d J h β) (torusProb J h β)
    (torusDepth (clockCentre d R)) (R+1) (H.terminal R) u (H.mass R) P

def Compatible (u : ℝ) (a : H.Laws) : Prop :=
  (∀ R, H.Step u R (a R)) ∧ ∀ R S (hRS : R ≤ S),
    pushMass (H.nextClip R S hRS) (a S) = a R

theorem next_count (R : ℕ) : Countable (H.Next R) := by
  have : Countable (H.Atom R) := H.count R
  unfold Next
  infer_instance

theorem next_trans (R S T : ℕ) (hRS : R ≤ S) (hST : S ≤ T) :
    H.nextClip R S hRS ∘ H.nextClip S T hST = H.nextClip R T (hRS.trans hST) := by
  have e : (clockInclude d hRS).trans (clockInclude d hST) =
      clockInclude d (hRS.trans hST) := Function.Embedding.ext (clockInclude_trans hRS hST)
  have h := clipAtom_trans (clockBins d J h β) (clockInclude d hRS) (clockInclude d hST)
  rw [e] at h
  exact funext fun z => Prod.ext (congrFun (H.clip_trans R S T hRS hST) z.1) (congrFun h z.2)

def extend {a : H.Laws} (ha : H.Compatible u a) : ClockPast d J h β where
  Atom := H.Next
  count := H.next_count
  terminal := fun _ z => z.2.2
  clip := H.nextClip
  terminal_clip := fun _ _ _ _ => rfl
  clip_trans := H.next_trans
  mass := a
  nonneg := fun R => (ha.1 R).1
  total := fun R => (ha.1 R).2.1
  project := ha.2

theorem step_clip (hu : 0 ≤ u) (R S : ℕ) (hRS : R ≤ S) {P : H.Next S → ℝ}
    (hP : H.Step u S P) : H.Step u R (pushMass (H.nextClip R S hRS) P) := by
  have : Nonempty (ClockCube d S) := ⟨clockCentre d S⟩
  have he := ClockSuffixLaw.clip hP (H.nonneg S) (H.total S) (clockBins_bounds d J h β)
    (heatThresholds_one _) hu (clockInclude d hRS) (torusProb J h β)
    _ _ (H.clip R S hRS) (H.terminal R) (H.terminal_clip R S hRS)
    (clockInclude_active hRS) (clockInclude_prob hRS J h β)
  rw [H.project] at he
  exact he

theorem eq (hd : 0 < d) (hu : 0 ≤ u) {a b : H.Laws} (ha : H.Compatible u a)
    (hb : H.Compatible u b) : a = b := by
  funext R
  have hz : ∀ᶠ m in atTop, massVariation (a R) (b R) ≤ clockTail d R m u := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    let S := R + d*(R+1) + m
    have hRS : R ≤ S := by dsimp [S]; omega
    have ht := cube_suffix_tv (J := J) (h := h) (β := β) (last := H.terminal S)
      (H.clip R S hRS) hd hu hRS (H.total S) (ha.1 S) (hb.1 S) m hm (by dsimp [S]; omega)
    change massVariation (pushMass (H.nextClip R S hRS) (a S))
      (pushMass (H.nextClip R S hRS) (b S)) ≤ _ at ht
    rwa [ha.2 R S hRS,hb.2 R S hRS] at ht
  exact (massVariation_zero (ha.1 R).2.1.summable (hb.1 R).2.1.summable).mp
    (le_antisymm (ge_of_tendsto (clockTail_tendsto d R u) hz) (massVariation_nonneg _ _))
end ClockPast

end
end IsingStability.Stopped

