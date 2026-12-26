import Plus31Trunc

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {E : Edges V} {K H : ℝ}

theorem raw_nn (hK : 0 ≤ K) (E : Edges V) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v)
    {f : Spin V → ℝ} (hf : Sign f) : 0 ≤ raw (energy K E h) f := by
  have hx := Finset.sum_nonneg (s := E.powerset)
    fun A _ => layer_good hK A hh Finset.univ f _ hf unit
  rw [sum_obs,show raw (energy K E h) (fun _ => 1) = mass (energy K E h) by simp [raw,mass]] at hx
  exact nonneg_of_mul_nonneg_left hx (mass_pos _)

theorem add_field (K : ℝ) (E : Edges V) (h : V → ℝ) (b : V) (t : ℝ) (x : Spin V) :
    energy K E (Function.update h b (h b + t)) x = energy K E h x + t * mag b x := by
  have he (i : V) : Function.update h b (h b+t) i * mag i x =
      h i * mag i x + if i = b then t * mag i x else 0 := by
    by_cases hb : i = b
    · subst i; simp [add_mul]
    simp [hb]
  simp [energy,he,Finset.sum_add_distrib,add_assoc]

theorem tilt (U : Spin V → ℝ) (o b : V) (t : ℝ) :
    let P := fun x => U x + t*mag b x
    mean P (mag o) =
      (mean U (mag o) + Real.tanh t * mean U (pairSign o b)) /
      (1 + Real.tanh t * mean U (mag b)) := by
  let P := fun x => U x + t*mag b x
  have he (x) : Real.exp (P x) =
      Real.cosh t * ((1 + Real.tanh t * mag b x)*Real.exp (U x)) := by
    dsimp [P]
    rw [Real.exp_add,SL.exp_edge t (mag b x) ((sign_at b).1 x)]
    unfold mag
    ring
  have hm : mass P = Real.cosh t * (mass U + Real.tanh t * raw U (mag b)) := by
    unfold mass raw
    simp_rw [he]
    simp only [add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  have ho : raw P (mag o) = Real.cosh t * (raw U (mag o)+Real.tanh t*raw U (pairSign o b)) := by
    unfold raw
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he,pairSign]
    ring
  change raw P (mag o) / mass P = (raw U (mag o)/mass U +
    Real.tanh t*(raw U (pairSign o b)/mass U))/(1+Real.tanh t*(raw U (mag b)/mass U))
  rw [ho,hm,mul_div_mul_left _ _ (Real.cosh_pos t).ne',
    ← mul_div_assoc,← mul_div_assoc,← add_div,← div_self (mass_pos U).ne',← add_div,
    div_div_div_cancel_right₀ (mass_pos U).ne']

end
end IsingStability.Stopped.Susc.Free.Light
