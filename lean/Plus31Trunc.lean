import Plus31Layer

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {E : Edges V} {K H : ℝ}

def raw (U f : Spin V → ℝ) := ∑ x, f x * Real.exp (U x)
def mass (U : Spin V → ℝ) := ∑ x, Real.exp (U x)

theorem mass_pos (U : Spin V → ℝ) : 0 < mass U :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem sum_obs (K : ℝ) (E : Edges V) (h : V → ℝ) (f g : Spin V → ℝ) :
    ∑ A ∈ E.powerset, obs (layer K A h Finset.univ) f g =
      raw (energy K E h) f * raw (energy K E h) g := by
  unfold obs raw
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum,expansion]
  ring

theorem trunc_scaled (hK : 0 ≤ K) (hH : 0 ≤ H) {h : V → ℝ} (hh : ∀ v, H ≤ h v)
    (o b : V) (f : V → ℕ) (hz : f o = 0)
    (hl : ∀ e ∈ E, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1) :
    let U := energy K E h
    raw U (pairSign o b) * mass U - raw U (mag o) * raw U (mag b) ≤
      rate H (f b) * (raw U (pairSign o b) * mass U) := by
  have hx := Finset.sum_le_sum (s := E.powerset) fun A ha =>
    gap_bound hK hH hh (A := A) (o := o) (b := b) f hz
      (fun e he => hl e (Finset.mem_powerset.mp ha he))
  simp only [gap,Finset.sum_sub_distrib,← Finset.mul_sum,sum_obs] at hx
  simpa only [raw,one_mul,mass] using hx

theorem raw_le (U : Spin V → ℝ) {f : Spin V → ℝ} (hf : Sign f) : raw U f ≤ mass U := by
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Real.exp_pos _).le ?_
  rcases hf.1 x with he|he <;> norm_num [he]

theorem truncated (hK : 0 ≤ K) (hH : 0 ≤ H) {h : V → ℝ} (hh : ∀ v, H ≤ h v)
    (o b : V) (f : V → ℕ) (hz : f o = 0)
    (hl : ∀ e ∈ E, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1) :
    let U := energy K E h
    mean U (pairSign o b) - mean U (mag o) * mean U (mag b) ≤ rate H (f b) := by
  let U := energy K E h
  have hm := mass_pos U
  have he : raw U (pairSign o b) ≤ mass U :=
    raw_le U ((sign_at o).mul (sign_at b))
  have hf := (trunc_scaled hK hH hh o b f hz hl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hm.le) (rate_pos _ _).le)
  change raw U (pairSign o b) / mass U -
    (raw U (mag o) / mass U) * (raw U (mag b) / mass U) ≤ _
  rw [div_mul_div_comm,← mul_div_mul_right _ _ hm.ne',← sub_div,div_le_iff₀ (mul_pos hm hm)]
  exact hf

end
end IsingStability.Stopped.Susc.Free.Light
