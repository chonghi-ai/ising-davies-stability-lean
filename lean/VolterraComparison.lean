import ExpColumns
import TaggedFTC

/-!
# Volterra comparison for a finite nonnegative matrix

Compare with the exact solution using the strictly positive weight
exp(t M) · 1. A positive maximum of the weighted difference would give
a supersolution touching f after strictly increasing the initial data.
The integral inequality forces a strict gap even at that point.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)

open scoped Matrix.Norms.Operator in
theorem propExp_hasDerivAt (i j : V) (t : ℝ) :
    HasDerivAt (fun s => propExp M s i j) ((M * propExp M t) i j) t := by
  let e : Matrix V V ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_apply_apply i j⟩
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' M t)

private def sol (q : V → ℝ) (t : ℝ) (i : V) := ∑ j, propExp M t i j * q j

private theorem sol_zero (q : V → ℝ) (i : V) : sol M q 0 i = q i := by
  simp [sol, propExp, Matrix.one_apply]

private theorem sol_deriv (q : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun s => sol M q s i) (∑ j, M i j * sol M q t j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (propExp_hasDerivAt M i j t).mul_const (q j))
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc] at h
  rw [Finset.sum_comm] at h
  simpa only [sol, Finset.mul_sum] using h

private theorem sol_cont (q : V → ℝ) (i : V) : Continuous (fun s => sol M q s i) :=
  continuous_iff_continuousAt.mpr fun t => (sol_deriv M q i t).continuousAt

private theorem sol_integral (q : V → ℝ) (i : V) (t : ℝ) (ht : 0 ≤ t) :
    HasTaggedIntegral t (fun s => ∑ j, M i j * sol M q s j) (sol M q t i - q i) := by
  rw [← sol_zero M q i]
  exact tagged_ftc ht (sol_deriv M q i)
    (continuous_finsetSum _ fun j _ => continuous_const.mul (sol_cont M q j))

theorem HasTaggedIntegral.mono_real {t a b : ℝ} {f g : ℝ → ℝ}
    (ha : HasTaggedIntegral t f a) (hb : HasTaggedIntegral t g b) (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc 0 t, f s ≤ g s) : a ≤ b := by
  apply le_of_tendsto_of_tendsto (ha.tendsto_right ht) (hb.tendsto_right ht)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [← taggedSum_right ht n hn, ← taggedSum_right ht n hn]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  exact mul_le_mul_of_nonneg_left (h _ (partition_tag _ k hk'))
    (sub_nonneg.mpr (partition_cell _ k hk').2.1)

private theorem sol_shift (q : V → ℝ) (C t : ℝ) (i : V) :
    sol M (fun j => q j + C) t i = sol M q t i + C * sol M (fun _ => 1) t i := by
  simp only [sol, mul_add, Finset.sum_add_distrib, mul_one, ← Finset.sum_mul, mul_comm C]

private theorem sol_one_pos (hM : ∀ i j, 0 ≤ M i j) (t : ℝ) (ht : 0 ≤ t) (i : V) :
    0 < sol M (fun _ => 1) t i := by
  have h : sol M (fun _ => 1) 0 i ≤ sol M (fun _ => 1) t i :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (propExp_time_mono M hM 0 t le_rfl ht i j) zero_le_one
  rw [sol_zero] at h
  exact lt_of_lt_of_le one_pos h

/-- The integral in the hypothesis is the limit of all tagged Riemann sums.
No sign assumption on f or bound on column sums is required here. -/
theorem volterra_comparison (hM : ∀ i j, 0 ≤ M i j)
    (T : ℝ) (hT : 0 ≤ T) (f : ℝ → V → ℝ)
    (hf : ∀ i, ContinuousOn (fun t => f t i) (Set.Icc 0 T))
    (hv : ∀ t ∈ Set.Icc 0 T, ∀ i, ∃ z : ℝ,
      HasTaggedIntegral t (fun s => ∑ j, M i j * f s j) z ∧ f t i ≤ f 0 i + z)
    (u : ℝ) (hu : u ∈ Set.Icc 0 T) (k : V) :
    f u k ≤ ∑ j, propExp M u k j * f 0 j := by
  change f u k ≤ sol M (f 0) u k
  by_contra! hbad
  let w (t : ℝ) (i : V) := sol M (fun _ => 1) t i
  let D (i : V) (t : ℝ) := (f t i - sol M (f 0) t i) / w t i
  have hw (t : ℝ) (ht : t ∈ Set.Icc 0 T) (i : V) : 0 < w t i :=
    sol_one_pos M hM t ht.1 i
  have hD (i : V) : ContinuousOn (D i) (Set.Icc 0 T) :=
    ((hf i).sub (sol_cont M (f 0) i).continuousOn).div
      (sol_cont M (fun _ => 1) i).continuousOn (fun t ht => (hw t ht i).ne')
  choose a ha hmax using fun i => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) (hD i)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => D j (a j))
    ⟨k, Finset.mem_univ _⟩
  let C := D i (a i)
  have hle (s : ℝ) (hs : s ∈ Set.Icc 0 T) (j : V) : D j s ≤ C :=
    (hmax j hs).trans (hi j (Finset.mem_univ _))
  have hC : 0 < C := lt_of_lt_of_le (div_pos (sub_pos.mpr hbad) (hw u hu k)) (hle u hu k)
  let q (j : V) := f 0 j + C
  have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 T) (j : V) : f s j ≤ sol M q s j := by
    have h := (div_le_iff₀ (hw s hs j)).mp (hle s hs j)
    unfold q
    rw [sol_shift]
    exact sub_le_iff_le_add'.mp h
  have htouch : f (a i) i = sol M q (a i) i := by
    have h : f (a i) i - sol M (f 0) (a i) i = C * w (a i) i :=
      (div_eq_iff (hw (a i) (ha i) i).ne').mp rfl
    unfold q
    rw [sol_shift]
    exact sub_eq_iff_eq_add'.mp h
  obtain ⟨z,hz,hf'⟩ := hv (a i) (ha i) i
  have hcmp := hz.mono_real (sol_integral M q i (a i) (ha i).1) (ha i).1
    (fun s hs => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hbound s ⟨hs.1, hs.2.trans (ha i).2⟩ j) (hM i j))
  rw [htouch] at hf'
  change z ≤ sol M q (a i) i - (f 0 i + C) at hcmp
  linarith only [hcmp, hf', hC]

end
end IsingStability.Stopped
