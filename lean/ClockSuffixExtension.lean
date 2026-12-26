import ClockSuffixPast

/-! # Existence and uniqueness of a fresh interval after any countable compatible history -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} {J h β u : ℝ}

namespace ClockPast
variable (H : ClockPast d J h β)

theorem subsequence (f : ℕ → H.Laws) (hl : ∀ i R, H.Step u R (f i R)) :
    ∃ (b : H.Laws) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ R z, Tendsto (fun i => f (φ i) R z) atTop (𝓝 (b R z)) := by
  let Z := Σ R, H.Next R
  let inst (R : ℕ) : Countable (H.Next R) := H.next_count R
  have : Countable Z := by unfold Z; infer_instance
  let w : ℕ → Z → ℝ := fun i z => f i z.1 z.2
  have hs : IsCompact {v : Z → ℝ | ∀ z, v z ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : Z => Set.Icc (0:ℝ) 1) (fun _ => isCompact_Icc)
  have hh (i : ℕ) (z : Z) : w i z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hl i z.1).1 z.2,le_hasSum (hl i z.1).2.1 z.2 (fun a _ => (hl i z.1).1 a)⟩
  obtain ⟨b,_,φ,hφ,hb⟩ := hs.tendsto_subseq (x:=w) hh
  exact ⟨fun R z => b ⟨R,z⟩,φ,hφ,fun R z => tendsto_pi_nhds.mp hb ⟨R,z⟩⟩

theorem exists_step (hu : 0 ≤ u) : ∃ a, H.Compatible u a := by
  let s := clockBins d J h β
  have hs := clockBins_bounds d J h β
  have h1 : 1 ∈ s := heatThresholds_one _
  have hr (R : ℕ) : ∃ P, H.Step u R P := by
    have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
    exact clockSuffix_exists _ _ _ (H.terminal R) (H.nonneg R) (H.total R)
      (clockRecordWeight_nonneg s hs hu) (clockRecordWeight_one s _ hs h1 hu)
  choose run hr using hr
  let f : ℕ → H.Laws := fun i R =>
    if hR : R ≤ i then pushMass (H.nextClip R i hR) (run i) else run R
  have hf (i R) : H.Step u R (f i R) := by
    by_cases hR : R ≤ i
    · rw [show f i R = pushMass (H.nextClip R i hR) (run i) from dite_eq_left hR]
      exact H.step_clip hu _ _ hR (hr i)
    simpa only [f,dite_eq_right hR] using hr R
  obtain ⟨r,hv⟩ := clockCentreValue_compatible d J h β u hu
  have hb (R) : Summable (clockSuffixBound (A := ClockCube d R) (s := s) (H.mass R) u) :=
    clockSuffixBound_summable (H.nonneg R) (H.total R)
      (clockRecordWeight_nonneg s hs hu)
      (clockEnvelope_summable s (r R) hs h1 (hv.1 R).1 (hv.1 R).2.1)
  obtain ⟨b,φ,hφ,hb'⟩ := H.subsequence f hf
  refine ⟨b,fun R => clockSuffixLaw_limit (fun i => hf (φ i) R) (hb R) (hb' R),?_⟩
  intro R S hRS
  funext z
  apply tendsto_nhds_unique
    (clockSuffix_push_limit (H.nextClip R S hRS)
      (fun i => hf (φ i) S) (hb S) (hb' S) z)
  apply (hb' R z).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop S)] with i hi
  change f (φ i) R z = pushMass (H.nextClip R S hRS) (f (φ i) S) z
  simp only [f,dite_eq_left hi,dite_eq_left (hRS.trans hi)]
  rw [pushMass_trans _ _ _ (hr (φ i)).2.1.summable,H.next_trans]

theorem unique_step (hd : 0 < d) (hu : 0 ≤ u) : ∃! a, H.Compatible u a := by
  obtain ⟨a,ha⟩ := H.exists_step hu
  exact ⟨a,ha,fun _ hb => H.eq hd hu hb ha⟩

end ClockPast

end
end IsingStability.Stopped

