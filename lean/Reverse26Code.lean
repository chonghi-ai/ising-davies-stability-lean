import Reverse26Tests

/-! # A countable family determining locally finite measures -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


open MeasurableSpace
instance intensity_sigma (d : ℕ) : SigmaFinite (intensity d) := by
  unfold intensity
  infer_instance

abbrev Base (d : ℕ) := ↥(countableGeneratingSet (Point d))

instance base_countable (d : ℕ) : Countable (Base d) :=
  (countable_countableGeneratingSet (α := Point d)).to_subtype

abbrev Index (d : ℕ) := ℕ × Finset (Base d)
abbrev Code (d : ℕ) := Index d → ℝ≥0∞

def meet (s : Finset (Base d)) := ⋂ i ∈ s, i.val

theorem meet_meas (s : Finset (Base d)) : MeasurableSet (meet s) :=
  MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_countableGeneratingSet i.property

theorem meet_pi (d : ℕ) : IsPiSystem (Set.range (meet (d:=d))) := by
  classical
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  exact ⟨s ∪ t,by
    ext x
    simp only [meet,Set.mem_iInter,Set.mem_inter_iff,Finset.mem_union]
    exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩⟩

theorem meet_gen (d : ℕ) :
    (inferInstance : MeasurableSpace (Point d)) = generateFrom (Set.range (meet (d:=d))) := by
  apply le_antisymm
  · refine (generateFrom_countableGeneratingSet (α := Point d)).symm.le.trans (generateFrom_mono ?_)
    intro A ha
    exact ⟨{⟨A,ha⟩},by simp [meet]⟩
  exact generateFrom_le (by rintro _ ⟨s,rfl⟩;exact meet_meas s)

def test (i : Index d) := meet i.2 ∩ spanningSets (intensity d) i.1

theorem test_meas (i : Index d) : MeasurableSet (test i) :=
  (meet_meas _).inter (measurableSet_spanningSets _ _)

theorem test_small (i : Index d) : intensity d (test i) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top _ _)).ne

def code (P : Measure (Point d)) : Code d := fun i => P (test i)

theorem code_measurable (d : ℕ) : Measurable (code (d:=d)) :=
  Measurable.of_eval fun i => Measure.measurable_coe (test_meas i)

theorem code_inj {P Q : Measure (Point d)} (hf : ∀ i, code P i ≠ ⊤)
    (he : code P = code Q) : P = Q := by
  have hx (n : ℕ) : test (d:=d) (n,∅) = spanningSets (intensity d) n := by
    simp [test,meet]
  refine Measure.ext_of_generateFrom_of_cover (meet_gen d)
    (Set.countable_range (spanningSets (intensity d))) (meet_pi d)
    (by rw [Set.sUnion_range,iUnion_spanningSets]) ?_ ?_ ?_
  · rintro _ ⟨n,rfl⟩
    rw [← hx n]
    exact hf _
  · rintro _ ⟨n,rfl⟩ _ ⟨s,rfl⟩
    exact congrFun he (n,s)
  rintro _ ⟨n,rfl⟩
  rw [← hx n]
  exact congrFun he (n,∅)

end Schedule
end ClockGrid
end
end IsingStability.Stopped
