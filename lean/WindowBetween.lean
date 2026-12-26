import WindowCylinder

/-!
# Interpolating feasible terminal events in a single window

The mixing parameter is allowed to depend on the window and time.
No joint law across different windows is inferred.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (x : A)

theorem markedWindow_mix (t a b r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : MarkedWindow s p depth k x t a) (hb : MarkedWindow s p depth k x t b) :
    MarkedWindow s p depth k x t ((1-r)*a+r*b) := by
  obtain ⟨f,hf,hfa⟩ := ha
  obtain ⟨g,hg,hgb⟩ := hb
  refine ⟨fun n w => (1-r)*f n w+r*g n w,?_,?_⟩
  · intro n w
    refine ⟨⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hr') (hf n w).1.1)
      (mul_nonneg hr (hg n w).1.1),?_⟩,?_⟩
    · exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hr') (hf n w).1.2)
        (mul_le_of_le_one_right hr (hg n w).1.2)).trans_eq (sub_add_cancel _ _)
    · intro v hv
      dsimp only
      rw [(hf n w).2 v hv, (hg n w).2 v hv]
      ring
  · refine ((hfa.mul_left (1-r)).add (hgb.mul_left r)).congr_fun ?_
    intro n
    simp only [wordResponse, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem markedWindow_of_between (t y : ℝ)
    (hl : cylinderMean s p depth k x false t ≤ y) (hu : y ≤ cylinderMean s p depth k x true t)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (ht : 0 ≤ t) :
    MarkedWindow s p depth k x t y := by
  let a := cylinderMean s p depth k x false t
  let b := cylinderMean s p depth k x true t
  change a ≤ y at hl
  change y ≤ b at hu
  have ha := cylinder_window s p depth k x hs h1 false t ht
  rcases (hl.trans hu).eq_or_lt with he|hlt
  · rwa [← hl.antisymm (hu.trans_eq he.symm)]
  let r := (y-a)/(b-a)
  have hpos := sub_pos.mpr hlt
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hpos.le
  have hr' : r ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hu a)
  have hy : (1-r)*a + r*b = y := by
    have he : r*(b-a) = y-a := div_mul_cancel₀ _ hpos.ne'
    linarith only [he]
  rw [← hy]
  exact markedWindow_mix s p depth k x t a b r hr hr' ha
    (cylinder_window s p depth k x hs h1 true t ht)

end
end IsingStability.Stopped

