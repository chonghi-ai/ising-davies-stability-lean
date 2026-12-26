import ClockSuffixBound

/-! # Uniqueness of two-time laws, with a bound uniform in the past -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


variable {d R S : ℕ} {J h β t u y : ℝ} {q : CubeLaws d J h β}
    {a b : CubePairLaws d J h β}

theorem cube_suffix_tv {X Y : Type} {Q : X → ℝ}
    {P W : X × ClockAtom (ClockCube d S) (clockBins d J h β) → ℝ}
    {last : X → Bool → Spin (ClockCube d S)} (f : X → Y)
    (hd : 0 < d) (hu : 0 ≤ u) (hRS : R ≤ S) (hmass : HasSum Q 1)
    (hp : ClockSuffixLaw (clockBins d J h β) (torusProb J h β)
      (torusDepth (clockCentre d S)) (S+1) last u Q P)
    (hw : ClockSuffixLaw (clockBins d J h β) (torusProb J h β)
      (torusDepth (clockCentre d S)) (S+1) last u Q W)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ S+1) :
    massVariation (pushMass (Prod.map f (clipAtom _ (clockInclude d hRS))) P)
      (pushMass (Prod.map f (clipAtom _ (clockInclude d hRS))) W) ≤
      clockTail d R m u := by
  have : Nonempty (ClockCube d S) := ⟨clockCentre d S⟩
  have he : Fintype.card (ClockCube d R) = (2*R+3)^d := torusSite_card _ _
  rw [clockTail,← he]
  refine (hp.tv hw hmass f (clockInclude d hRS)).trans
    (suffixBad_bound _ _ _ _ _ (clockBins_bounds d J h β) (heatThresholds_one _)
      torusNbr (2*d) (by positivity) (fun i => (torusNbr_card (by omega) i).le)
      (torusDepth_step _) ?_ m hm ?_ u hu)
  · intro i σ τ ha
    have hs : (∑ j ∈ torusNbr i, spinSign (σ j)) = ∑ j ∈ torusNbr i, spinSign (τ j) :=
      Finset.sum_congr rfl fun j hj => congrArg spinSign (ha j hj)
    simp only [torusProb,graphField,hs]
  · intro i
    exact (Nat.add_le_add_right (clockInclude_depth_bound hRS i) m).trans hbuf

theorem cube_pair_tv (hd : 0 < d) (hu : 0 ≤ u) (hRS : R ≤ S)
    {Q : ClockJoint (ClockCube d S) (clockBins d J h β)}
    {P W : ClockPairMass (ClockCube d S) (clockBins d J h β)}
    (hq : CubeWitness d S J h β t y Q) (hp : CubePairLaw d S J h β u Q P)
    (hw : CubePairLaw d S J h β u Q W)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ S+1) :
    massVariation (clockPairClip _ (clockInclude d hRS) P)
      (clockPairClip _ (clockInclude d hRS) W) ≤ clockTail d R m u :=
  cube_suffix_tv (J := J) (h := h) (β := β) (P := P) (W := W)
    (last := fun z : ClockAtom (ClockCube d S) (clockBins d J h β) => z.2) (clipAtom _ (clockInclude d hRS))
    hd hu hRS hq.mass_one hp hw m hm hbuf

theorem compatible_pairs_eq (hd : 0 < d) (hu : 0 ≤ u)
    (hq : CompatibleCubes d J h β t y q) (ha : CompatiblePairs d J h β u q a)
    (hb : CompatiblePairs d J h β u q b) : a = b := by
  funext R
  have hz : ∀ᶠ m in atTop, massVariation (a R) (b R) ≤ clockTail d R m u := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    let S := R + d*(R+1) + m
    have hRS : R ≤ S := by dsimp [S]; omega
    have ht := cube_pair_tv hd hu hRS (hq.1 S) (ha.1 S) (hb.1 S) m hm (by dsimp [S]; omega)
    rwa [ha.2 R S hRS,hb.2 R S hRS] at ht
  exact (massVariation_zero (ha.1 R).2.1.summable (hb.1 R).2.1.summable).mp
    (le_antisymm (ge_of_tendsto (clockTail_tendsto d R u) hz) (massVariation_nonneg _ _))

theorem compatible_pairs_unique (hd : 0 < d) (hu : 0 ≤ u)
    (hq : CompatibleCubes d J h β t y q) :
    ∃! a, CompatiblePairs d J h β u q a := by
  obtain ⟨a,ha⟩ := hq.extend_pair hu
  exact ⟨a,ha,fun _ hb => compatible_pairs_eq hd hu hq hb ha⟩

end
end IsingStability.Stopped


