import ClockMeasureSeed

/-! # Discrete convergence of events under the common probability -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


/-- Pointwise eventual agreement is enough to pass probabilities to the limit. -/
theorem stable_events (A : ℕ → Set Seed) (B : Set Seed) (hm : ∀ n, MeasurableSet (A n))
    (he : ∀ t : Seed, ∀ᶠ n in atTop, t ∈ A n ↔ t ∈ B) :
    MeasurableSet B ∧ Tendsto (fun n => seedLaw (A n)) atTop (𝓝 (seedLaw B)) := by
  let L (n : ℕ) := ⋂ m ≥ n, A m
  let U (n : ℕ) := ⋃ m ≥ n, A m
  have hl : (⋃ n, L n) = B := by
    ext t
    obtain ⟨k,hk⟩ := eventually_atTop.1 (he t)
    constructor
    · intro h
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      exact (hk (max n k) (le_max_right _ _)).mp
        (Set.mem_iInter₂.mp hn _ (le_max_left _ _))
    exact fun h => Set.mem_iUnion.mpr ⟨k,Set.mem_iInter₂.mpr fun m hm' => (hk m hm').mpr h⟩
  have hu : (⋂ n, U n) = B := by
    ext t
    obtain ⟨k,hk⟩ := eventually_atTop.1 (he t)
    constructor
    · intro h
      obtain ⟨m,h1,h2⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp h k)
      exact (hk m h1).mp h2
    exact fun h => Set.mem_iInter.mpr fun n => Set.mem_iUnion₂.mpr
      ⟨max n k,le_max_left _ _,(hk _ (le_max_right _ _)).mpr h⟩
  have hmL : Monotone L := by
    intro i j hij t ht
    exact Set.mem_iInter₂.mpr fun m h => Set.mem_iInter₂.mp ht _ (hij.trans h)
  have hmU : Antitone U := by
    intro i j hij t ht
    obtain ⟨m,h1,h2⟩ := Set.mem_iUnion₂.mp ht
    exact Set.mem_iUnion₂.mpr ⟨m,hij.trans h1,h2⟩
  have hlo := tendsto_measure_iUnion_atTop (μ := seedLaw) hmL
  have hup := tendsto_measure_iInter_atTop (μ := seedLaw)
    (fun n => (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hm m).nullMeasurableSet)
    hmU ⟨0,measure_ne_top _ _⟩
  rw [hl] at hlo
  rw [hu] at hup
  refine ⟨hl ▸ (show MeasurableSet (⋃ n,L n) from MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hm m),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
    (fun n => measure_mono fun _ h => Set.mem_iInter₂.mp h n le_rfl)
    (fun n => measure_mono fun _ h => Set.mem_iUnion₂.mpr ⟨n,le_rfl,h⟩)

end ClockGrid
end
end IsingStability.Stopped
