import SuscCov

/-! # One positive interaction cannot decrease a sign mean, and susceptibility is at least one -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


variable {V : Type} [Fintype V] [DecidableEq V] {f g H : Spin V → ℝ}

theorem add_interaction (h : Twin H) (hf : Sign f) (hg : Sign g) {a : ℝ} (ha : 0 ≤ a) :
    (∑ x, f x * Real.exp (H x)) / (∑ x, Real.exp (H x)) ≤
    (∑ x, f x * Real.exp (H x + a*g x)) / (∑ x, Real.exp (H x + a*g x)) := by
  let c := (Real.exp a + Real.exp (-a))/2
  let s := (Real.exp a - Real.exp (-a))/2
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  have he (x) : Real.exp (H x + a*g x) =
      c * Real.exp (H x) + s * (g x * Real.exp (H x)) := by
    unfold c s
    rw [Real.exp_add]
    rcases hg.1 x with hx|hx
    · simp only [hx,mul_one,one_mul]
      ring
    · simp only [hx,mul_neg_one,neg_one_mul]
      ring
  have hu : (∑ x, f x * Real.exp (H x + a*g x)) =
      c * (∑ x, f x * Real.exp (H x)) + s * (∑ x, f x * g x * Real.exp (H x)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he]
    ring
  rw [div_le_div_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty),hu]
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (griffiths h hf hg) hs]

variable {d L : ℕ} {J β : ℝ}

theorem corr_self (J β : ℝ) (i : TorusSite d L) : corr J β i i = 1 := by
  refine Eq.trans ?_ (gibbsProb_sum d L J 0 β)
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : x i <;> simp [spinSign]

theorem chi_one (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (d : ℕ) : 1 ≤ chi d L J β := by
  rw [chi,le_div_iff₀ (volume_pos hl d),one_mul,volume_card]
  change _ ≤ second J β (Finset.univ : Finset (TorusSite d L))
  rw [second_eq]
  calc
    _ = ∑ _i : TorusSite d L, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← corr_self J β i]
      exact Finset.single_le_sum (f := corr J β i) (fun _ _ => corr_nonneg hJ hb _ _)
        (Finset.mem_univ i)

end Susc
end
end IsingStability.Stopped

