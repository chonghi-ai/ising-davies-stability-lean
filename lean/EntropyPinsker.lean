import EntropyCalculus

/-! # Finite Pinsker inequality with the sharp factor

Along the line from the constant density to f, the entropy Hessian
dominates the square of the L1 distance by completing a square.
Continuity handles densities vanishing on part of the support.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


variable {U : Type} [Fintype U] (p f : U → ℝ)

def entLine (s : ℝ) (y : U) : ℝ := 1 + s * (f y - 1)
def entVariation : ℝ := ∑ y, p y * |f y - 1|
def entSlope (s : ℝ) : ℝ := ∑ y, p y * ((f y - 1) * Real.log (entLine f s y))
def entCurvature (s : ℝ) : ℝ := ∑ y, p y * ((f y - 1)^2 / entLine f s y)
def entCurve (s : ℝ) : ℝ := ∑ y, p y * (entLine f s y * Real.log (entLine f s y))

omit [Fintype U] in
theorem entLine_deriv (s : ℝ) (y : U) :
    HasDerivAt (fun t => entLine f t y) (f y-1) s := by
  simpa only [one_mul,entLine] using ((hasDerivAt_id' s).mul_const (f y-1)).const_add 1

omit [Fintype U] in
theorem entLine_pos (hf : ∀ y, 0 ≤ f y) (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) (y : U) :
    0 < entLine f s y := by
  unfold entLine
  linarith only [h1,mul_nonneg hs (hf y)]

theorem entSlope_deriv (hf : ∀ y, 0 ≤ f y) (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) :
    HasDerivAt (entSlope p f) (entCurvature p f s) s := by
  have he (y : U) := (entropy_log_deriv (entLine_pos f hf s hs h1 y)).comp s (entLine_deriv f s y)
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    (fun y _ => ((he y).const_mul (f y - 1)).const_mul (p y))).congr_deriv ?_
  exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring

theorem entCurve_deriv (hf : ∀ y, 0 ≤ f y) (hp : ∑ y, p y = 1)
    (hm : ∑ y, p y * f y = 1) (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) :
    HasDerivAt (entCurve p f) (entSlope p f s) s := by
  have he (y : U) := (entropy_mul_log_deriv (entLine_pos f hf s hs h1 y)).comp s
    (entLine_deriv f s y)
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    (fun y _ => (he y).const_mul (p y))).congr_deriv ?_
  rw [show entSlope p f s = ((∑ y, p y * f y) - ∑ y, p y) + entSlope p f s by rw [hm,hp];ring]
  unfold entSlope
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem entCurvature_bound (hf : ∀ y, 0 ≤ f y) (hp : ∑ y, p y = 1)
    (hn : ∀ y, 0 ≤ p y) (hm : ∑ y, p y * f y = 1)
    (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) :
    entVariation p f ^ 2 ≤ entCurvature p f s := by
  let V := entVariation p f
  have hg : ∑ y, p y * entLine f s y = 1 := by
    simp only [entLine,mul_add,mul_one,mul_left_comm (p _) s,mul_sub,
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hp,hm]
    rw [← Finset.sum_mul,hp]
    ring
  have hx (y) : 2 * V * |f y - 1| - V^2 * entLine f s y ≤ (f y-1)^2 / entLine f s y := by
    rw [le_div_iff₀ (entLine_pos f hf s hs h1 y)]
    have he := sq_nonneg (|f y - 1| - V * entLine f s y)
    rw [sub_sq,sq_abs] at he
    linarith only [he]
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => mul_le_mul_of_nonneg_left (hx y) (hn y))
  have ha : ∑ y, p y * |f y - 1| = V := rfl
  simp only [mul_sub,mul_left_comm (p _) (2 * V),mul_left_comm (p _) (V^2),
    Finset.sum_sub_distrib, ← Finset.mul_sum,ha,hg] at he
  change V ^ 2 ≤ ∑ y, p y * ((f y-1)^2 / entLine f s y)
  linarith only [he]

theorem entSlope_bound (hf : ∀ y, 0 ≤ f y) (hp : ∑ y, p y = 1)
    (hn : ∀ y, 0 ≤ p y) (hm : ∑ y, p y * f y = 1)
    (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) :
    entVariation p f ^ 2 * s ≤ entSlope p f s := by
  let V := entVariation p f
  let g (t : ℝ) := entSlope p f t - V^2 * t
  have hd (t) (ht : 0 ≤ t) (ht' : t ≤ s) : ∃ z, 0 ≤ z ∧ HasDerivAt g z t := by
    refine ⟨_,?_,(entSlope_deriv p f hf t ht (ht'.trans_lt h1)).fun_sub
      ((hasDerivAt_id' t).const_mul (V^2))⟩
    rw [mul_one]
    exact sub_nonneg.mpr (entCurvature_bound p f hf hp hn hm t ht (ht'.trans_lt h1))
  exact sub_nonneg.mp (entropy_rising s hs g (by simp [g,entSlope,entLine])
    (fun t h => (hd t h.1 h.2).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht ht' => hd t ht.le ht'))

theorem entCurve_bound (hf : ∀ y, 0 ≤ f y) (hp : ∑ y, p y = 1)
    (hn : ∀ y, 0 ≤ p y) (hm : ∑ y, p y * f y = 1)
    (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) :
    entVariation p f ^ 2 * s^2 / 2 ≤ entCurve p f s := by
  let V := entVariation p f
  let g (t : ℝ) := entCurve p f t - V^2 * t^2/2
  have hd (t) (ht : 0 ≤ t) (ht' : t ≤ s) : ∃ z, 0 ≤ z ∧ HasDerivAt g z t := by
    have he : HasDerivAt (fun u : ℝ => V^2 * u^2 / 2) (V^2 * t) t := by
      refine ((((hasDerivAt_id' t).pow 2).const_mul (V^2)).div_const 2).congr_deriv ?_
      norm_num
      ring
    refine ⟨_,?_,(entCurve_deriv p f hf hp hm t ht (ht'.trans_lt h1)).fun_sub he⟩
    exact sub_nonneg.mpr (entSlope_bound p f hf hp hn hm t ht (ht'.trans_lt h1))
  exact sub_nonneg.mp (entropy_rising s hs g (by simp [g,entCurve,entLine])
    (fun t h => (hd t h.1 h.2).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht ht' => hd t ht.le ht'))

theorem entropy_pinsker (hf : ∀ y, 0 ≤ f y) (hp : ∑ y, p y = 1)
    (hn : ∀ y, 0 ≤ p y) (hm : ∑ y, p y * f y = 1) :
    (∑ y, p y * |f y - 1|)^2 / 2 ≤ ∑ y, p y * (f y * Real.log (f y)) := by
  have hl : ContinuousAt (fun t : ℝ => entVariation p f ^ 2 * t^2 / 2) 1 :=
    ((((hasDerivAt_id' (1:ℝ)).pow 2).const_mul (entVariation p f ^ 2)).div_const 2).continuousAt
  have hr : ContinuousAt (entCurve p f) 1 := by
    refine tendsto_finsetSum Finset.univ fun y _ => ?_
    exact ((entropy_mul_log_cont.tendsto _).comp
      (entLine_deriv f 1 y).continuousAt.tendsto).const_mul _
  have he : entVariation p f ^ 2 * 1^2 / 2 ≤ entCurve p f 1 := by
    refine le_of_tendsto_of_tendsto (hl.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
      (hr.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_mem_nhdsWithin,
      (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht hp'
    exact entCurve_bound p f hf hp hn hm t (le_of_lt hp') ht
  simpa [entVariation,entCurve,entLine] using he

end
end IsingStability.Stopped
