import Plus31Tilt

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {E : Edges V} {K H : ℝ}

theorem gain (hK : 0 ≤ K) (hH : 0 ≤ H) {h : V → ℝ} (hh : ∀ v, H ≤ h v)
    (o b : V) (f : V → ℕ) (hz : f o = 0)
    (hl : ∀ e ∈ E, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1)
    {t : ℝ} (ht : 0 ≤ t) :
    mean (energy K E (Function.update h b (h b+t))) (mag o) -
    mean (energy K E h) (mag o) ≤ rate H (f b) := by
  let U := energy K E h
  have hm : 0 ≤ mean U (mag b) :=
    div_nonneg (raw_nn hK E (fun v => hH.trans (hh v)) (sign_at b)) (mass_pos U).le
  have ht' := (SL.tanh_bounds ht).1
  have he : 1 ≤ 1+Real.tanh t * mean U (mag b) := le_add_of_nonneg_right (mul_nonneg ht' hm)
  have hv : energy K E (Function.update h b (h b+t)) = fun x => U x + t*mag b x :=
    funext (add_field K E h b t)
  have hc : mean U (pairSign o b) - mean U (mag o) * mean U (mag b) ≤ rate H (f b) :=
    truncated hK hH hh o b f hz hl
  rw [hv,tilt,sub_le_iff_le_add,div_le_iff₀ (lt_of_lt_of_le zero_lt_one he)]
  have hh' := (mul_le_mul_of_nonneg_left hc ht').trans
    (mul_le_mul_of_nonneg_right ((Real.tanh_lt_one t).le.trans he) (rate_pos _ _).le)
  change _ ≤ (_ + mean U (mag o)) * _
  linarith only [hh']

def augment (h v : V → ℝ) (S : Finset V) (i : V) := h i + if i ∈ S then v i else 0

theorem gains (hK : 0 ≤ K) (hH : 0 ≤ H) {h : V → ℝ} (hh : ∀ v, H ≤ h v)
    (o : V) (S : Finset V) (r : ℕ)
    (hl : ∀ b ∈ S, ∃ f : V → ℕ, f o = 0 ∧ f b = r ∧
      ∀ e ∈ E, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1)
    {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    mean (energy K E (augment h v S)) (mag o) - mean (energy K E h) (mag o)
      ≤ S.card * rate H r := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show augment h v ∅ = h by funext i; simp [augment]]
    simp
  | @insert b S hb ih =>
    obtain ⟨f,hz,hb',hL⟩ := hl b (Finset.mem_insert_self _ _)
    have he : augment h v (insert b S) =
        Function.update (augment h v S) b (augment h v S b+v b) := by
      funext i
      by_cases hi : i = b
      · subst i; simp [augment,hb]
      simp [augment,hi]
    have hm (i : V) : H ≤ augment h v S i := by
      unfold augment
      exact (hh i).trans (le_add_of_nonneg_right (by split;exact hv _;exact le_rfl))
    have h1 := gain hK hH hm o b f hz hL (hv b)
    have h2 := ih (fun i hi => hl i (Finset.mem_insert_of_mem hi))
    rw [hb'] at h1
    rw [he,Finset.card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one]
    linarith only [h1,h2]

end
end IsingStability.Stopped.Susc.Free.Light
