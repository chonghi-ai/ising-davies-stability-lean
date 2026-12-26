import Plus31Cancel

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Edges V} {K H : ℝ}

def rate (H : ℝ) (n : ℕ) := ((Real.cosh H ^ 2)^(n+1))⁻¹

theorem rate_pos (H : ℝ) (n : ℕ) : 0 < rate H n :=
  inv_pos.mpr (pow_pos (pow_pos (Real.cosh_pos _) _) _)

theorem gap_bound (hK : 0 ≤ K) (hH : 0 ≤ H) {h : V → ℝ} (hh : ∀ v, H ≤ h v)
    {o b : V} (f : V → ℕ) (hz : f o = 0)
    (hl : ∀ e ∈ A, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1) :
    gap (layer K A h Finset.univ) o b ≤
    rate H (f b) * obs (layer K A h Finset.univ) (pairSign o b) (fun _ => 1) := by
  have hp := layer_good hK A (fun v => hH.trans (hh v))
  have hf : Sign (pairSign o b) := (sign_at o).mul (sign_at b)
  by_cases ho : o ∈ block A b
  · let X := block A b
    let U := Finset.univ \ X
    have hd : Disjoint X U := Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
    have hu : X ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have ht := restore hK A hH hh X U hd hf unit
    rw [hu] at ht
    rw [ghost_close,rate,le_inv_mul_iff₀ (pow_pos (pow_pos (Real.cosh_pos _) _) _)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (hp U (mag o) (mag b) (sign_at o) (sign_at b))) (by positivity)) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_pow₀ (cosh_ge hH)) (size f ho hz hl)) (hp U _ _ hf unit)).trans ht
  rw [cancel K A h ho]
  exact mul_nonneg (rate_pos _ _).le (hp _ _ _ hf unit)

def energy (K : ℝ) (E : Edges V) (h : V → ℝ) (x : Spin V) :=
  field K E x + ∑ i, h i * mag i x

omit [DecidableEq V] in
theorem expansion (K : ℝ) (E : Edges V) (h : V → ℝ) (x y : Spin V) :
    ∑ A ∈ E.powerset, layer K A h Finset.univ x y =
    Real.exp (energy K E h x) * Real.exp (energy K E h y) := by
  have he : ∑ A ∈ E.powerset, bonds2 K A x y =
      Real.exp (field K E x + field K E y) := by
    have hs (e) : 1 + edge K e x y = Real.exp (K/2 * (line e x + line e y)) := by
      unfold edge
      ring
    simp only [bonds2,← Finset.prod_one_add,hs,← Real.exp_sum,mul_add (K/2),
      Finset.sum_add_distrib]
    rfl
  have hg : ghosts h Finset.univ x y =
      Real.exp ((∑ i, h i * mag i x)+(∑ i, h i * mag i y)) := by
    simp only [ghosts,site,← Real.exp_sum,mul_add,Finset.sum_add_distrib]
    rfl
  simp only [layer,← Finset.mul_sum,he,hg,energy,← Real.exp_add]
  congr 1
  ring

end
end IsingStability.Stopped.Susc.Free.Light
