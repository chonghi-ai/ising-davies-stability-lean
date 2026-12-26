import PhaseStatic

/-!
# CDR input and odd-side weak mixing

Only the static, positive-field, dimensionless specialization of CDR
Theorem 1.2 is an input. Even a bound for sufficiently large odd sides
is sufficient. No estimate on the time evolution is requested from CDR.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

def CDRInput (d : ℕ) : Prop :=
  ∀ K H : ℝ, 0 < K → 0 < H →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ r : ℕ in atTop,
      cubeSpread d K H 1 r ≤ C * Real.exp (-c*(2*(r:ℝ)+1))

def CubeWeakMixing (d : ℕ) (J h β : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ,
    cubeSpread d J h β r ≤ C * Real.exp (-c*(2*(r:ℝ)+1))

/-- Enlarge the prefactor on a finite prefix without changing the rate. -/
theorem odd_side_prefix (f : ℕ → ℝ) (C c : ℝ) (hC : 0 < C)
    (he : ∀ᶠ r : ℕ in atTop, f r ≤ C * Real.exp (-c*(2*(r:ℝ)+1))) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, f r ≤ D * Real.exp (-c*(2*(r:ℝ)+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let w (r : ℕ) := |f r| / Real.exp (-c*(2*(r:ℝ)+1))
  have hw (r : ℕ) : 0 ≤ w r := div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hs : 0 ≤ ∑ r ∈ Finset.range N, w r := Finset.sum_nonneg fun r _ => hw r
  refine ⟨C + ∑ r ∈ Finset.range N, w r,add_pos_of_pos_of_nonneg hC hs,fun r => ?_⟩
  rcases lt_or_ge r N with hr|hr
  · apply (le_abs_self _).trans
    apply (div_le_iff₀ (Real.exp_pos _)).mp
    exact (Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_range.mpr hr)).trans
      (le_add_of_nonneg_left hC.le)
  · exact (hN r hr).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) (Real.exp_pos _).le)

theorem cdr_weak_mixing {d : ℕ} (J h β : ℝ) (hJ : 0 < J) (hh : h ≠ 0) (hβ : 0 < β)
    (hcd : CDRInput d) : CubeWeakMixing d J h β := by
  obtain ⟨C,c,hC,hc,he⟩ := hcd (β*J) |β*h| (mul_pos hβ hJ)
    (abs_pos.mpr (mul_ne_zero hβ.ne' hh))
  simp only [cubeSpread_abs_scale] at he
  obtain ⟨D,hD,hf⟩ := odd_side_prefix _ _ _ hC he
  exact ⟨D,c,hD,hc,hf⟩

theorem cube_weak_mixing_radius (d : ℕ) (J h β : ℝ) :
    CubeWeakMixing d J h β ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ,
      cubeSpread d J h β r ≤ C * Real.exp (-c*(r:ℝ)) := by
  constructor
  · rintro ⟨C,c,hC,hc,hb⟩
    refine ⟨C * Real.exp (-c),2*c,by positivity,by positivity,fun r => ?_⟩
    rw [mul_assoc,← Real.exp_add,show -c + -(2*c)*(r:ℝ) = -c*(2*(r:ℝ)+1) by ring]
    exact hb r
  · rintro ⟨C,c,hC,hc,hb⟩
    refine ⟨C * Real.exp (c/2),c/2,by positivity,by positivity,fun r => ?_⟩
    rw [mul_assoc,← Real.exp_add,show c/2 + -(c/2)*(2*(r:ℝ)+1) = -c*(r:ℝ) by ring]
    exact hb r

end
end IsingStability.Stopped
