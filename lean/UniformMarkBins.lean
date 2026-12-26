import UniformMarkRaw
import ClockConcatMass

/-! # Independent raw marks and their product cell probabilities -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


def law (n : ℕ) : Measure (Fin n → Mark) := Measure.pi (fun _ => unitLaw)

instance law_probability (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

variable {n : ℕ}

theorem independent (E : Fin n → Set Mark) (u : Finset (Fin n)) :
    law n ((u : Set (Fin n)).pi E) = ∏ j ∈ u, unitLaw (E j) :=
  Measure.pi_pi_finset (fun _ => unitLaw) E u

theorem rectangles (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1) :
    law n {v | ∀ i, (v i).val ∈ Set.Ioc (a i) (b i)} =
      ∏ i, ENNReal.ofReal (b i-a i) := by
  let E (i : Fin n) : Set Mark := {w | w.val ∈ Set.Ioc (a i) (b i)}
  have hh : {v : Fin n → Mark | ∀ i, (v i).val ∈ Set.Ioc (a i) (b i)} = Set.univ.pi E := by
    ext v
    simp [Set.mem_pi,E]
  rw [hh,law,Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => unitLaw_interval _ _ (ha i) (hb i)

variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

def bins (v : Fin n → Mark) : Fin n → ↥s := bin s h1 ∘ v

theorem bins_eq_pi (m : Fin n → ↥s) :
    {v | bins s h1 v = m} = Set.univ.pi (fun j => {w | bin s h1 w = m j}) := by
  ext v
  simp [funext_iff,bins,Set.mem_pi]

theorem bins_measurable (m : Fin n → ↥s) :
    MeasurableSet {v | bins s h1 v = m} := by
  rw [bins_eq_pi]
  exact MeasurableSet.univ_pi fun _ => bin_measurable _ _ _

include hs in
theorem product_nonneg (m : Fin n → ↥s) : 0 ≤ cellProduct s m :=
  Finset.prod_nonneg fun j _ => Midpoint.mass_nonneg s (hs _ (m j).property).1

include hs in
theorem law_bins (m : Fin n → ↥s) :
    law n {v | bins s h1 v = m} = ENNReal.ofReal (cellProduct s m) := by
  rw [bins_eq_pi,law,Measure.pi_pi,cellProduct,ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun j _ => bin_law _ _ _ (hs _ (m j).property).2
  · exact fun j _ => Midpoint.mass_nonneg s (hs _ (m j).property).1

include hs in
theorem record {A : Type} [Fintype A] (t : ℝ) (ht : 0 ≤ t) (a : ClockRecord A s) :
    ENNReal.ofReal (orderedClockMass A t a.1) * law a.1 {v | bins s h1 v = a.2.2} =
      ENNReal.ofReal (clockRecordWeight s t a) := by
  rw [law_bins s h1 hs,clockRecordWeight,ENNReal.ofReal_mul (by unfold orderedClockMass; positivity)]

end UniformMark
end
end IsingStability.Stopped
