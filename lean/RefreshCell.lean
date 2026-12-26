import UniformMarkExternal

/-! # Uniform resampling inside one threshold cell -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal

variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

theorem lower_nonneg (m : ↥s) : 0 ≤ Midpoint.left s m.val :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

def redraw (m : ↥s) (v : Mark) : Mark :=
  if h : 0 < Midpoint.mass s m.val then
    ⟨Midpoint.left s m.val + Midpoint.mass s m.val * v.val, by
      have hv := mul_pos h v.property.1
      have hu := mul_le_of_le_one_right h.le v.property.2
      exact ⟨add_pos_of_nonneg_of_pos (lower_nonneg s m) hv, by
        have he := (hs _ m.property).2
        unfold Midpoint.mass at *
        linarith⟩⟩
  else v

theorem redraw_measurable (m : ↥s) : Measurable (redraw s hs m) := by
  by_cases h : 0 < Midpoint.mass s m.val
  · unfold redraw
    simp only [dite_eq_left h]
    exact (measurable_const.add (measurable_const.mul measurable_subtypeVal)).subtype_mk
  · unfold redraw
    simp only [dite_eq_right h]
    exact measurable_id

theorem redraw_bin (m : ↥s) (v : Mark) (h : 0 < Midpoint.mass s m.val) :
    bin s h1 (redraw s hs m v) = m := by
  rw [bin_iff,redraw,dite_eq_left h]
  refine ⟨lt_add_of_pos_right _ (mul_pos h v.property.1),?_⟩
  have hu := mul_le_of_le_one_right h.le v.property.2
  change Midpoint.left s m.val + Midpoint.mass s m.val * v.val ≤ m.val
  unfold Midpoint.mass at *
  linarith

theorem redraw_volume (m : ↥s) (E : Set Mark) :
    ENNReal.ofReal (Midpoint.mass s m.val) * unitLaw ((redraw s hs m) ⁻¹' E) =
    unitLaw (E ∩ {u | bin s h1 u = m}) := by
  have h0 := Midpoint.mass_nonneg s (hs _ m.property).1
  rcases h0.eq_or_lt with hz|h
  · have hq : unitLaw {u | bin s h1 u = m} = 0 := by
      rw [bin_law s h1 m (hs _ m.property).2,← hz,ENNReal.ofReal_zero]
    rw [← hz,ENNReal.ofReal_zero,zero_mul,measure_mono_null Set.inter_subset_right hq]
  let a := Midpoint.left s m.val
  let b := Midpoint.mass s m.val
  have hb : 0 < b := h
  have he : a + b = m.val := by unfold a b Midpoint.mass; ring
  let D := Subtype.val '' (E ∩ {u | bin s h1 u = m})
  have hp : Subtype.val '' ((redraw s hs m) ⁻¹' E) =
      (b * ·) ⁻¹' ((a + ·) ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨redraw s hs m v,⟨hv,redraw_bin s h1 hs m v h⟩,by rw [redraw,dite_eq_left h]⟩
    · rintro ⟨v,⟨hv,hm⟩,hvx⟩
      have hi := (bin_iff s h1 v m).mp hm
      change v.val = a + b * x at hvx
      have ht : a < v.val := hi.1
      have hu : v.val ≤ m.val := hi.2
      have hx : x ∈ Set.Ioc (0:ℝ) 1 := by
        constructor
        · apply pos_of_mul_pos_right _ hb.le
          linarith
        · apply le_of_mul_le_mul_left _ hb
          linarith
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      have hh : redraw s hs m ⟨x,hx⟩ = v := by
        apply Subtype.ext
        rw [redraw,dite_eq_left h]
        exact hvx.symm
      exact show redraw s hs m ⟨x,hx⟩ ∈ E from hh.symm ▸ hv
  rw [unitLaw_apply,unitLaw_apply,hp,Real.volume_preimage_mul_left hb.ne',
    measure_preimage_add,← mul_assoc,← ENNReal.ofReal_mul h.le,abs_of_pos (inv_pos.mpr hb)]
  change ENNReal.ofReal (b * b⁻¹) * volume D = volume D
  rw [mul_inv_cancel₀ hb.ne',ENNReal.ofReal_one,one_mul]

end UniformMark
end
end IsingStability.Stopped


