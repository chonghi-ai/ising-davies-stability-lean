import Cut27Defs
import EntropyCalculus

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {V L : Type} (p q : L → V) {K : ℝ}

theorem tanh_bounds (hK : 0 ≤ K) : 0 ≤ Real.tanh K ∧ Real.tanh K ≤ K := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
  refine ⟨div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (by norm_num)) (Real.cosh_pos _).le, (div_le_iff₀ (Real.cosh_pos _)).mpr ?_⟩
  have h := entropy_log_ratio (Real.exp K / Real.exp (-K))
    ((one_le_div (Real.exp_pos _)).mpr (Real.exp_le_exp.mpr (by linarith)))
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at h
  field_simp at h
  rw [Real.cosh_eq]
  linarith only [h]

theorem exp_edge (K z : ℝ) (hz : z = 1 ∨ z = -1) :
    Real.exp (K*z) = Real.cosh K * (1 + Real.tanh K * z) := by
  rw [Real.tanh_eq_sinh_div_cosh,mul_add,mul_one,←mul_assoc,
    mul_div_cancel₀ _ (Real.cosh_pos _).ne']
  rcases hz with rfl | rfl
  · simp [Real.cosh_add_sinh]
  · simp only [mul_neg_one,←sub_eq_add_neg,Real.cosh_sub_sinh]

theorem weight_expand (K : ℝ) (A : Finset L) (x : Spin V) :
    Real.exp (logWt p q K A x) = Real.cosh K ^ A.card *
      ∑ B ∈ A.powerset, Real.tanh K ^ B.card * char p q B x := by
  unfold logWt
  rw [Real.exp_sum]
  have he (e : L) := exp_edge K _ (((sign_at (p e)).mul (sign_at (q e))).1 x)
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_one_add,char]

theorem sign_char (A : Finset L) : Sign (char p q A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Sign,char]
  | @insert e A he ih =>
    have h := (((sign_at (p e)).mul (sign_at (q e)))).mul ih
    rw [show char p q (insert e A) = fun x => spinSign (x (p e)) * spinSign (x (q e)) * char p q A x by funext x; rw [char,char,Finset.prod_insert he]]
    exact h

variable [Fintype V] [DecidableEq V]

open Classical in
theorem orthogonal (A : Finset L) (a b : V) :
    ∑ x : Spin V, (spinSign (x a) * spinSign (x b)) * char p q A x =
      if Sources p q A a b then (Fintype.card (Spin V) : ℝ) else 0 := by
  have hf := (sign_at a).mul (sign_at b)
  have hg := sign_char p q A
  split_ifs with h
  · simp only [show ∀ x, char p q A x = spinSign (x a) * spinSign (x b) from h]
    have hh (x : Spin V) : spinSign (x a) * spinSign (x b) *
        (spinSign (x a) * spinSign (x b)) = 1 := by
      rcases hf.1 x with hx | hx <;> norm_num [hx]
    simp [hh]
  unfold Sources at h
  push Not at h
  obtain ⟨z,hz⟩ := h
  have hn : spinSign (z a) * spinSign (z b) * char p q A z = -1 := by
    rcases hf.1 z with h₁ | h₁ <;> rcases hg.1 z with h₂ | h₂ <;> norm_num [h₁,h₂] at hz <;> norm_num [h₁,h₂]
  have he := Equiv.sum_comp (turn z) (fun x => spinSign (x a) * spinSign (x b) * char p q A x)
  simp only [(hf.mul hg).2,hn,neg_one_mul,Finset.sum_neg_distrib] at he
  linarith only [he]

end
end IsingStability.Stopped.Susc.Free.SL
