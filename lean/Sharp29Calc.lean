import Sharp29Expand

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
variable {V L : Type} [Fintype V] [DecidableEq V] (p q : L → V)

theorem obs_deriv (H : Finset L) (f : Spin V → ℝ) (K : ℝ) :
    HasDerivAt (fun t => obs p q t H f)
      (∑ e ∈ H, obs p q K H (fun x => f x * sgn (p e) (q e) x)) K := by
  have he (x : Spin V) : HasDerivAt (fun t => Real.exp (logWt p q t H x))
      (Real.exp (logWt p q K H x) * ∑ e ∈ H, sgn (p e) (q e) x) K := by
    let m := ∑ e ∈ H, sgn (p e) (q e) x
    have hx (t : ℝ) : logWt p q t H x = m * t := by
      rw [mul_comm, logWt, ← Finset.mul_sum]
      rfl
    simp_rw [hx]
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm m] using hasDerivAt_exp_smul_const m K
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    (fun x _ => (he x).const_mul (f x))).congr_deriv ?_
  simp only [obs, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open Filter Topology

theorem ratio_deriv {f g : ℝ → ℝ} {u v K : ℝ}
    (hf : HasDerivAt f u K) (hg : HasDerivAt g v K) (hp : ∀ t, 0 < g t) :
    HasDerivAt (fun t => f t/g t) (u/g K - f K/g K*(v/g K)) K := by
  have ht : Tendsto g (𝓝[≠] K) (𝓝 (g K)) := hg.continuousAt.mono_left nhdsWithin_le_nhds
  have ha := (hf.tendsto_slope.div ht (hp K).ne').sub
    ((hg.tendsto_slope.div ht (hp K).ne').const_mul (f K/g K))
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ha.congr' (Eventually.of_forall (fun y => ?_))
  simp only [slope_def_field,Pi.div_apply]
  have hx := hp K
  have hy := hp y
  field_simp
  ring

theorem corr_deriv (H : Finset L) (a b : V) (K : ℝ) :
    HasDerivAt (fun t => corr p q t H a b)
      (∑ e ∈ H, (obs p q K H (fun x => sgn a b x * sgn (p e) (q e) x) /
        (∑ x, Real.exp (logWt p q K H x)) - corr p q K H a b * corr p q K H (p e) (q e))) K := by
  have hh : HasDerivAt (fun t => ∑ x, Real.exp (logWt p q t H x))
      (∑ e ∈ H, obs p q K H (sgn (p e) (q e))) K := by
    simpa only [obs,one_mul] using obs_deriv p q H (fun _ => 1) K
  refine (ratio_deriv (obs_deriv p q H (sgn a b) K) hh
    (fun t => Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)).congr_deriv ?_
  rw [Finset.sum_div,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  rfl

end
end IsingStability.Stopped.Susc.Free.SL.FK
