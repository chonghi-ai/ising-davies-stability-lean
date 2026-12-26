import ClockConcatLimit

/-! # Spatially compatible two-time cube laws for any two nonnegative durations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

abbrev CubePairLaws (d : ℕ) (J h β : ℝ) :=
  ∀ R, ClockPairMass (ClockCube d R) (clockBins d J h β)

abbrev CubePairLaw (d R : ℕ) (J h β u : ℝ)
    (Q : ClockJoint (ClockCube d R) (clockBins d J h β))
    (P : ClockPairMass (ClockCube d R) (clockBins d J h β)) : Prop :=
  ClockPairLaw (clockBins d J h β) (torusProb J h β)
    (torusDepth (clockCentre d R)) (R+1) u Q P

def CompatiblePairs (d : ℕ) (J h β u : ℝ) (q : CubeLaws d J h β)
    (a : CubePairLaws d J h β) : Prop :=
  (∀ R, CubePairLaw d R J h β u (q R) (a R)) ∧
    ∀ R S (hRS : R ≤ S), clockPairClip _ (clockInclude d hRS) (a S) = a R

variable {d R S : ℕ} {J h β t u y : ℝ} {q : CubeLaws d J h β}
    {a : CubePairLaws d J h β}

theorem cubePair_subsequence (f : ℕ → CubePairLaws d J h β)
    (hl : ∀ i R, CubePairLaw d R J h β u (q R) (f i R)) :
    ∃ (b : CubePairLaws d J h β) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ R z, Tendsto (fun i => f (φ i) R z) atTop (𝓝 (b R z)) := by
  let Z := Σ R, ClockPair (ClockCube d R) (clockBins d J h β)
  let inst (R : ℕ) : Countable (ClockAtom (ClockCube d R) (clockBins d J h β)) := by infer_instance
  have : Countable Z := by unfold Z ClockPair; infer_instance
  let w : ℕ → Z → ℝ := fun i z => f i z.1 z.2
  have hs : IsCompact {v : Z → ℝ | ∀ z, v z ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : Z => Set.Icc (0:ℝ) 1) (fun _ => isCompact_Icc)
  have hh (i : ℕ) (z : Z) : w i z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hl i z.1).1 z.2,le_hasSum (hl i z.1).2.1 z.2 (fun a _ => (hl i z.1).1 a)⟩
  obtain ⟨b,_,φ,hφ,hb⟩ := hs.tendsto_subseq (x:=w) hh
  exact ⟨fun R z => b ⟨R,z⟩,φ,hφ,fun R z => tendsto_pi_nhds.mp hb ⟨R,z⟩⟩

theorem CompatibleCubes.extend_pair (hq : CompatibleCubes d J h β t y q) (hu : 0 ≤ u) :
    ∃ a, CompatiblePairs d J h β u q a := by
  let s := clockBins d J h β
  have hs := clockBins_bounds d J h β
  have h1 : 1 ∈ s := heatThresholds_one _
  let run : CubePairLaws d J h β := fun R => clockPairFrom s (torusProb J h β) u (q R)
  have hr (R) : CubePairLaw d R J h β u (q R) (run R) :=
    clockPairFrom_law s _ _ _ _ (fun _ => (hq.1 R).1 _ _ _ _) (hq.1 R).mass_one
      (clockRecordWeight_nonneg s hs hu) (clockRecordWeight_one s _ hs h1 hu)
  let f : ℕ → CubePairLaws d J h β := fun i R =>
    if hR : R ≤ i then clockPairClip s (clockInclude d hR) (run i) else run R
  have hf (i R) : CubePairLaw d R J h β u (q R) (f i R) := by
    by_cases hR : R ≤ i
    · rw [show f i R = clockPairClip s (clockInclude d hR) (run i) from dite_eq_left hR,
        ← hq.2 R i hR]
      exact ClockPairLaw.clip (hr i) (hq.1 i) hs h1 hu _ _ _ _
        (clockInclude_active hR) (clockInclude_prob hR J h β)
    simpa only [f,dite_eq_right hR] using hr R
  obtain ⟨r,hv⟩ := clockCentreValue_compatible d J h β u hu
  have hb (R) : Summable (clockPairBound (q R) u) :=
    clockPairBound_summable (fun _ => (hq.1 R).1 _ _ _ _) (hq.1 R).mass_one
      (clockRecordWeight_nonneg s hs hu)
      (clockEnvelope_summable s (r R) hs h1 (hv.1 R).1 (hv.1 R).2.1)
  obtain ⟨b,φ,hφ,hb'⟩ := cubePair_subsequence f hf
  refine ⟨b,fun R => clockPairLaw_limit (fun i => hf (φ i) R) (hb R) (hb' R),?_⟩
  intro R S hRS
  funext z
  apply tendsto_nhds_unique
    (clockPair_push_limit (clipClockPair s (clockInclude d hRS))
      (fun i => hf (φ i) S) (hb S) (hb' S) z)
  apply (hb' R z).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop S)] with i hi
  have e : (clockInclude d hRS).trans (clockInclude d hi) =
      clockInclude d (hRS.trans hi) := Function.Embedding.ext (clockInclude_trans hRS hi)
  change f (φ i) R z = clockPairClip s (clockInclude d hRS) (f (φ i) S) z
  simp only [f,dite_eq_left hi,dite_eq_left (hRS.trans hi)]
  rw [clockPairClip_trans s (clockInclude d hRS) (clockInclude d hi) (hr (φ i)).2.1.summable,e]

def clockMergedCubes (a : CubePairLaws d J h β) : CubeLaws d J h β :=
  fun R => clockMergedLaw _ (a R)

theorem CompatiblePairs.merged (ha : CompatiblePairs d J h β u q a)
    (hq : CompatibleCubes d J h β t y q) (hu : 0 ≤ u) :
    ∃ z, CompatibleCubes d J h β (t+u) z (clockMergedCubes a) := by
  have hm (R) : ∃ z, CubeWitness d R J h β (t+u) z (clockMergedCubes a R) :=
    ClockPairLaw.merged (ha.1 R) (hq.1 R) (clockBins_bounds d J h β)
      (heatThresholds_one _) (clockBins_mem J h β) hu
  have hproj (R S) (hRS : R ≤ S) :
      projectJoint _ (clockInclude d hRS) (clockMergedCubes a S) = clockMergedCubes a R := by
    unfold clockMergedCubes
    rw [← clockMergedLaw_clip _ _ (ha.1 S).2.1.summable,ha.2 R S hRS]
  obtain ⟨z,hz⟩ := hm 0
  refine ⟨z,?_,hproj⟩
  intro R
  obtain ⟨w,hw⟩ := hm R
  have h := hw.project (Nat.zero_le R)
  rw [hproj] at h
  exact h.2.2.2.unique hz.2.2.2 ▸ hw

theorem compatible_pair_join {z : ℝ} {w : CubeLaws d J h β} (hd : 0 < d)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hq : CompatibleCubes d J h β t y q)
    (hw : CompatibleCubes d J h β (t+u) z w) :
    ∃ a, CompatiblePairs d J h β u q a ∧ clockMergedCubes a = w := by
  obtain ⟨a,ha⟩ := hq.extend_pair hu
  obtain ⟨_,hm⟩ := ha.merged hq hu
  exact ⟨a,ha,(compatible_clock_joint_unique hd (add_nonneg ht hu) hm hw).2⟩

theorem uInfinity_two_times (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ q a, CompatibleCubes d J h β t (uInfinity d J h β t) q ∧
      CompatiblePairs d J h β u q a ∧
      CompatibleCubes d J h β (t+u) (uInfinity d J h β (t+u)) (clockMergedCubes a) := by
  obtain ⟨q,hq⟩ := uInfinity_compatible hd J h β hJ hβ t ht
  obtain ⟨w,hw⟩ := uInfinity_compatible hd J h β hJ hβ (t+u) (add_nonneg ht hu)
  obtain ⟨a,ha,rfl⟩ := compatible_pair_join hd ht hu hq hw
  exact ⟨q,a,hq,ha,hw⟩

end
end IsingStability.Stopped
