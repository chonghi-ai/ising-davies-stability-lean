import Sharp29Weight

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

def act (K : ℝ) := Real.exp (2*K) - 1

theorem act_nn {K : ℝ} (hk : 0 ≤ K) : 0 ≤ act K :=
  sub_nonneg.mpr (Real.one_le_exp (by positivity))

theorem exp_step (K : ℝ) (x : Spin V) (e : L) :
    Real.exp (K * (spinSign (x (p e)) * spinSign (x (q e)))) =
      Real.exp (-K) * (1 + if x (p e) = x (q e) then act K else 0) := by
  change Real.exp (K * sgn (p e) (q e) x) = _
  split_ifs with h
  · rw [sgn_one h,mul_one, act, show 1 + (Real.exp (2*K)-1) = Real.exp (2*K) by ring, ← Real.exp_add]
    ring_nf
  simp [sgn_neg h]

theorem exp_sum (H : Finset L) (K : ℝ) (x : Spin V) :
    Real.exp (logWt p q K H x) = Real.exp (-K)^H.card *
      ∑ A ∈ H.powerset, (if Sat p q A x then act K ^ A.card else 0) := by
  rw [logWt,Real.exp_sum]
  simp only [exp_step,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_one_add]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs with h
  · rw [←Finset.prod_const]
    exact Finset.prod_congr rfl fun e he => ite_eq_left (h e he)
  unfold Sat at h
  push Not at h
  obtain ⟨e,he,hx⟩ := h
  exact Finset.prod_eq_zero he (ite_eq_right hx)

variable [Fintype V] [DecidableEq V]

def mass (t : ℝ) (H : Finset L) := ∑ A ∈ H.powerset, wt p q t A

def obs (K : ℝ) (H : Finset L) (f : Spin V → ℝ) := ∑ x, f x * Real.exp (logWt p q K H x)

theorem obs_eq (H : Finset L) (K : ℝ) (f : Spin V → ℝ) :
    obs p q K H f = Real.exp (-K)^H.card *
      ∑ A ∈ H.powerset, act K ^ A.card * spinSum p q A f := by
  simp only [obs, exp_sum, spinSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun x _ => ?_
  split <;> ring

theorem norm_eq (H : Finset L) (K : ℝ) :
    (∑ x, Real.exp (logWt p q K H x)) = Real.exp (-K)^H.card * mass p q (act K) H := by
  simpa [obs,mass,wt,cnt] using obs_eq p q H K (fun _ => 1)

theorem mass_pos (H : Finset L) (K : ℝ) : 0 < mass p q (act K) H := by
  have ht : 0 < ∑ x, Real.exp (logWt p q K H x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [norm_eq] at ht
  exact pos_of_mul_pos_right ht (by positivity)

theorem link_eq (H : Finset L) (K : ℝ) (a b : V) :
    (∑ A ∈ H.powerset, link p q a b A * wt p q (act K) A) =
      corr p q K H a b * mass p q (act K) H := by
  change _ = (obs p q K H (sgn a b) / _) * _
  rw [obs_eq,norm_eq, mul_div_mul_left _ _ (by positivity : (Real.exp (-K))^H.card ≠ 0),
    div_mul_cancel₀ _ (mass_pos p q H K).ne']
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [spin_pair,wt]
  ring

end
end IsingStability.Stopped.Susc.Free.SL.FK
