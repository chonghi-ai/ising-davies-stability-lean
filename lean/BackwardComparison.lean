import VolterraComparison

/-!
# Comparison by backward increments

The scalar functions need not be differentiable. At the weighted
maximum, touch a single component from above by a differentiable
function. The factor (1+t) makes the differential inequality strict.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

/-- A differentiable upper support at a time t > 0 inherits the upper
bound on backward increments. -/
theorem backward_touch {f g : ℝ → ℝ} {t b v : ℝ} (ht : 0 < t)
    (hfg : ∀ s ∈ Set.Icc 0 t, f s ≤ g s) (htouch : f t = g t)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), f t - f (t-h) ≤ h * (b+ε))
    (hg : HasDerivAt g v t) : v ≤ b := by
  have hd : HasDerivAt (fun h => g t - g (t-h)) v (0 : ℝ) := by
    have h := hg.comp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub t) (sub_zero t).symm
    simpa [Function.comp_def] using h.const_sub (g t)
  have hl : Tendsto (fun h : ℝ => (g t - g (t-h)) / h) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add, sub_zero, sub_self, smul_eq_mul, ← div_eq_inv_mul] using
      hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  by_contra! h
  obtain ⟨c,hc,hv⟩ := exists_between h
  apply not_le.mpr hv
  apply le_of_tendsto hl
  filter_upwards [hb (c-b) (sub_pos.mpr hc), Ioo_mem_nhdsGT ht] with r hr hrt
  rw [div_le_iff₀ hrt.1, ← htouch, mul_comm]
  rw [add_sub_cancel] at hr
  exact (sub_le_sub_left (hfg (t-r)
    ⟨sub_nonneg.mpr hrt.2.le, sub_le_self _ hrt.1.le⟩) _).trans hr

variable {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)

/-- A solution for arbitrary initial data. -/
def propSolution (q : V → ℝ) (t : ℝ) (i : V) := ∑ j, propExp M t i j * q j

theorem propSolution_zero (q : V → ℝ) (i : V) : propSolution M q 0 i = q i := by
  simp [propSolution, propExp, Matrix.one_apply]

theorem propSolution_deriv (q : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun s => propSolution M q s i) (∑ j, M i j * propSolution M q t j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (propExp_hasDerivAt M i j t).mul_const (q j))
  simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc] at h
  rw [Finset.sum_comm] at h
  simpa only [propSolution, Finset.mul_sum] using h

theorem propSolution_cont (q : V → ℝ) (i : V) :
    Continuous (fun s => propSolution M q s i) :=
  continuous_iff_continuousAt.mpr fun t => (propSolution_deriv M q i t).continuousAt

theorem propSolution_one_pos (hM : ∀ i j, 0 ≤ M i j) (t : ℝ) (ht : 0 ≤ t) (i : V) :
    0 < propSolution M (fun _ => 1) t i := by
  have h : propSolution M (fun _ => 1) 0 i ≤ propSolution M (fun _ => 1) t i :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (propExp_time_mono M hM 0 t le_rfl ht i j) zero_le_one
  rw [propSolution_zero] at h
  exact lt_of_lt_of_le one_pos h

private def strictBarrier (q : V → ℝ) (C t : ℝ) (i : V) :=
  propSolution M q t i + C * ((t+1) * propSolution M (fun _ => 1) t i)

private theorem strictBarrier_deriv (q : V → ℝ) (C t : ℝ) (i : V) :
    HasDerivAt (fun s => strictBarrier M q C s i)
      ((∑ j, M i j * strictBarrier M q C t j) + C * propSolution M (fun _ => 1) t i) t := by
  have hd := (propSolution_deriv M q i t).add
    ((((hasDerivAt_id' t).add_const 1).mul (propSolution_deriv M (fun _ => 1) i t)).const_mul C)
  unfold strictBarrier
  simp only [mul_add, Finset.sum_add_distrib,
    mul_left_comm (M i _) C, mul_left_comm (M i _) (t+1), ← Finset.mul_sum]
  convert hd using 1
  ring

/-- A local upper bound on backward increments suffices for propagation. -/
theorem backward_comparison (hM : ∀ i j, 0 ≤ M i j)
    (T : ℝ) (hT : 0 ≤ T) (f : ℝ → V → ℝ)
    (hf : ∀ i, Continuous (fun t => f t i))
    (hb : ∀ t : ℝ, 0 < t → t ≤ T → ∀ i, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), f t i - f (t-h) i ≤ h * ((∑ j, M i j * f t j) + ε))
    (k : V) :
    f T k ≤ ∑ j, propExp M T k j * f 0 j := by
  change f T k ≤ propSolution M (f 0) T k
  by_contra! hbad
  let w (t : ℝ) (i : V) := (t+1) * propSolution M (fun _ => 1) t i
  let D (i : V) (t : ℝ) := (f t i - propSolution M (f 0) t i) / w t i
  have hw (t : ℝ) (ht : t ∈ Set.Icc 0 T) (i : V) : 0 < w t i :=
    mul_pos (add_pos_of_nonneg_of_pos ht.1 one_pos) (propSolution_one_pos M hM t ht.1 i)
  have hD (i : V) : ContinuousOn (D i) (Set.Icc 0 T) :=
    ((hf i).sub (propSolution_cont M (f 0) i)).continuousOn.div
      ((continuous_id'.add continuous_const).mul (propSolution_cont M (fun _ => 1) i)).continuousOn
      (fun t ht => (hw t ht i).ne')
  choose a ha hmax using fun i => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) (hD i)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => D j (a j))
    ⟨k, Finset.mem_univ _⟩
  let C := D i (a i)
  have hle (s : ℝ) (hs : s ∈ Set.Icc 0 T) (j : V) : D j s ≤ C :=
    (hmax j hs).trans (hi j (Finset.mem_univ _))
  have hC : 0 < C := lt_of_lt_of_le
    (div_pos (sub_pos.mpr hbad) (hw T ⟨hT, le_rfl⟩ k)) (hle T ⟨hT, le_rfl⟩ k)
  have ht : 0 < a i := by
    refine (ha i).1.lt_of_ne ?_
    intro h0
    have h : D i (a i) = 0 := by simp [← h0, D, propSolution_zero]
    exact hC.ne' h
  let g := strictBarrier M (f 0) C
  have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 T) (j : V) : f s j ≤ g s j :=
    sub_le_iff_le_add'.mp ((div_le_iff₀ (hw s hs j)).mp (hle s hs j))
  have htouch : f (a i) i = g (a i) i :=
    sub_eq_iff_eq_add'.mp ((div_eq_iff (hw (a i) (ha i) i).ne').mp (show D i (a i) = C from rfl))
  have hcmp := backward_touch (f := fun t => f t i) (g := fun t => g t i) ht
    (fun s hs => hbound s ⟨hs.1, hs.2.trans (ha i).2⟩ i) htouch
    (hb (a i) ht (ha i).2 i) (strictBarrier_deriv M (f 0) C (a i) i)
  have hmono : ∑ j, M i j * f (a i) j ≤ ∑ j, M i j * g (a i) j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound _ (ha i) j) (hM i j)
  exact (lt_add_of_pos_right _ (mul_pos hC (propSolution_one_pos M hM (a i) ht.le i))).not_ge
    (hcmp.trans hmono)

end
end IsingStability.Stopped
