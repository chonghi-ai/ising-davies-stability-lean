import Plus31Match
import Plus31Outer

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {K H : ℝ}

theorem trunc_nn (hK : 0 ≤ K) (E : Edges V) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (o b : V) :
    let U := energy K E h
    mean U (mag o) * mean U (mag b) ≤ mean U (pairSign o b) := by
  let U := energy K E h
  have hx := Finset.sum_nonneg (s := E.powerset) fun A _ => gap_nn hK A hh o b
  rw [show (∑ A ∈ E.powerset, gap (layer K A h Finset.univ) o b) =
      raw U (pairSign o b) * mass U - raw U (mag o) * raw U (mag b) by
    simp only [gap,Finset.sum_sub_distrib,sum_obs,raw,U,mass,one_mul]] at hx
  have hm := mass_pos U
  change raw U (mag o) / mass U * (raw U (mag b) / mass U) ≤ raw U (pairSign o b) / mass U
  rw [div_mul_div_comm,← mul_div_mul_right (raw U (pairSign o b)) _ hm.ne']
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hx) (mul_pos hm hm).le

theorem gain_nn (hK : 0 ≤ K) (E : Edges V) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (o b : V) {t : ℝ} (ht : 0 ≤ t) :
    mean (energy K E h) (mag o) ≤
      mean (energy K E (Function.update h b (h b+t))) (mag o) := by
  let U := energy K E h
  have hm : 0 ≤ mean U (mag b) := div_nonneg (raw_nn hK E hh (sign_at b)) (mass_pos U).le
  have ht' := (SL.tanh_bounds ht).1
  have hv : energy K E (Function.update h b (h b+t)) = fun x => U x + t*mag b x :=
    funext (add_field K E h b t)
  rw [hv,tilt,le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht' hm))]
  change mean U (mag o) * _ ≤ _
  rw [mul_add,mul_one,mul_left_comm (mean U (mag o))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (trunc_nn hK E hh o b) ht')

theorem gains_nn (hK : 0 ≤ K) (E : Edges V) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (o : V) (S : Finset V) {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    mean (energy K E h) (mag o) ≤ mean (energy K E (augment h v S)) (mag o) := by
  induction S using Finset.induction_on with
  | empty => rw [show augment h v ∅ = h by funext i; simp [augment]]
  | @insert b S hb ih =>
    have he : augment h v (insert b S) =
        Function.update (augment h v S) b (augment h v S b+v b) := by
      funext i
      by_cases hi : i = b
      · subst i; simp [augment,hb]
      simp [augment,hi]
    have hm (i : V) : 0 ≤ augment h v S i := by
      unfold augment
      exact add_nonneg (hh i) (by split;exact hv _;exact le_rfl)
    rw [he]
    exact ih.trans (gain_nn hK E hm o b (hv b))

theorem plus_abs (d r : ℕ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    |cubeMean d K H 1 r true - free d r K H| ≤ (shell d r).card * rate H r := by
  have he : free d r K H ≤ cubeMean d K H 1 r true := by
    rw [cubeMean,frozen_mean K H _ _ (by omega) hK,extfield]
    exact gains_nn hK _ (fun _ => hH) (phaseOrigin d r) (shell d r) (lift_nn hK)
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  exact plus_free d r hK hH

end
end IsingStability.Stopped.Susc.Free.Light
