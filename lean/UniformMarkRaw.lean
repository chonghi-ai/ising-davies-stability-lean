import ClockLawInput
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Uniform marks on the right-closed unit interval -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


abbrev Mark := ↥(Set.Ioc (0:ℝ) 1)

def unitLaw : Measure Mark := Measure.comap Subtype.val (volume : Measure ℝ)

theorem unitLaw_apply (E : Set Mark) :
    unitLaw E = volume ((Subtype.val : Mark → ℝ) '' E) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ioc).comap_apply _ _

theorem unitLaw_one : unitLaw Set.univ = 1 := by
  rw [unitLaw_apply,Set.image_univ,Subtype.range_val,Real.volume_Ioc]
  simp

instance unitLaw_probability : IsProbabilityMeasure unitLaw := ⟨unitLaw_one⟩

theorem unitLaw_interval (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitLaw {v | v.val ∈ Set.Ioc a b} = ENNReal.ofReal (b-a) := by
  have h : (Subtype.val : Mark → ℝ) '' {v | v.val ∈ Set.Ioc a b} = Set.Ioc a b := by
    ext x
    constructor
    · rintro ⟨_,hx,rfl⟩
      exact hx
    · exact fun h => ⟨⟨x,ha.trans_lt h.1,h.2.trans hb⟩,h,rfl⟩
  rw [unitLaw_apply,h,Real.volume_Ioc]

variable (s : Finset ℝ) (h1 : 1 ∈ s)

def bin (v : Mark) : ↥s := (clockCell_partition s h1 v.property).choose

theorem bin_cell (v : Mark) : v.val ∈ clockCell s (bin s h1 v) :=
  (clockCell_partition s h1 v.property).choose_spec.1

theorem bin_iff (v : Mark) (m : ↥s) :
    bin s h1 v = m ↔ v.val ∈ clockCell s m := by
  constructor
  · rintro rfl
    exact bin_cell _ _ _
  · exact fun h => (clockCell_partition s h1 v.property).unique (bin_cell s h1 v) h

theorem bin_test (v : Mark) {p : ℝ} (hp : p ∈ s) :
    v.val ≤ p ↔ Midpoint.mark s (bin s h1 v).val ≤ p := by
  have h0 := v.property.1.le.trans (bin_cell s h1 v).2
  rw [Midpoint.mark_le_iff s h0 hp]
  exact clockCell_le_iff s (bin_cell s h1 v) hp

theorem bin_measurable (m : ↥s) : MeasurableSet {v | bin s h1 v = m} := by
  simp only [bin_iff]
  exact measurable_subtypeVal measurableSet_Ioc

theorem bin_law (m : ↥s) (hm : m.val ≤ 1) :
    unitLaw {v | bin s h1 v = m} = ENNReal.ofReal (Midpoint.mass s m.val) := by
  simp only [bin_iff]
  exact unitLaw_interval _ _ (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) hm

end UniformMark
end
end IsingStability.Stopped
