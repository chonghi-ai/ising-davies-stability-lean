import Cut27Expand
import Free26Coupling

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Rep (V : Type) := Spin V → Spin V → ℝ

def obs (W : Rep V) (f g : Spin V → ℝ) :=
  ∑ x, ∑ y, (f x * g y) * W x y

def Good (W : Rep V) := ∀ f g : Spin V → ℝ, Sign f → Sign g → 0 ≤ obs W f g

theorem start : Good (fun _ _ : Spin V => 1) := by
  intro f g hf hg
  have aux (k : Spin V → ℝ) (hk : Sign k) : 0 ≤ ∑ x, k x := by
    simpa using positive_zero k hk
  simpa only [obs,mul_one,← Finset.mul_sum,← Finset.sum_mul] using
    mul_nonneg (aux f hf) (aux g hg)

omit [Fintype V] [DecidableEq V] in
theorem unit : Sign (fun _ : Spin V => 1) := by simp [Sign]

omit [Fintype V] [DecidableEq V] in
theorem expo {f : Spin V → ℝ} (hf : Sign f) (a : ℝ) (x : Spin V) :
    Real.exp (a*f x) = Real.cosh a + Real.sinh a * f x := by
  rcases hf.1 x with h|h
  · simp [h,Real.cosh_add_sinh]
  simp only [h,mul_neg_one,← sub_eq_add_neg,Real.cosh_sub_sinh]

variable {W : Rep V} {a c : ℝ}

theorem cosh_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have h1 := Real.exp_le_exp.mpr hy
  have h2 := Real.exp_le_exp.mpr (show -x ≤ y by linarith)
  have hp := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  rw [Real.cosh_eq,Real.cosh_eq,Real.exp_neg,Real.exp_neg]
  rw [Real.exp_neg] at hp
  have := Real.exp_pos x
  have := Real.exp_pos y
  field_simp at hp ⊢
  linarith only [hp]

theorem cosh_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.cosh x := by
  simpa using cosh_mono le_rfl hx

theorem lift_obs (W : Rep V) (f g : Spin V → ℝ) {u : Spin V → ℝ} (hu : Sign u) (a : ℝ) :
    obs (fun x y => Real.exp (a*(u x+u y))*W x y) f g =
    Real.cosh a ^ 2 * obs W f g +
    Real.cosh a * Real.sinh a * obs W (fun x => f x * u x) g +
    Real.cosh a * Real.sinh a * obs W f (fun y => g y * u y) +
    Real.sinh a ^ 2 * obs W (fun x => f x * u x) (fun y => g y * u y) := by
  unfold obs
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_add a,Real.exp_add,expo hu,expo hu]
  ring

theorem lift_ge (hW : Good W) {u f g : Spin V → ℝ} (hu : Sign u) (ha : 0 ≤ a)
    (hf : Sign f) (hg : Sign g) :
    Real.cosh a ^ 2 * obs W f g ≤ obs (fun x y => Real.exp (a*(u x+u y))*W x y) f g := by
  rw [lift_obs W f g hu a]
  have hp := mul_nonneg (Real.cosh_pos a).le (show 0 ≤ Real.sinh a by rw [Real.sinh_eq]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num))
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg hp (hW _ _ (hf.mul hu) hg)))
    (mul_nonneg hp (hW _ _ hf (hg.mul hu))))
    (mul_nonneg (sq_nonneg _) (hW _ _ (hf.mul hu) (hg.mul hu)))

theorem Good.add (hW : Good W) {u : Spin V → ℝ} (hu : Sign u) (ha : 0 ≤ a) :
    Good (fun x y => Real.exp (a*(u x+u y))*W x y) := by
  intro f g hf hg
  exact (mul_nonneg (sq_nonneg _) (hW _ _ hf hg)).trans (lift_ge hW hu ha hf hg)

theorem Good.opened (hW : Good W) {u : Spin V → ℝ} (hu : Sign u) (ha : 0 ≤ a) :
    Good (fun x y => (Real.exp (a*(u x+u y))-1)*W x y) := by
  intro f g hf hg
  have he := sub_nonneg.mpr ((le_mul_of_one_le_left (hW _ _ hf hg)
    (one_le_pow₀ (cosh_ge ha))).trans (lift_ge hW hu ha hf hg))
  simpa only [obs,sub_mul,one_mul,mul_sub,Finset.sum_sub_distrib] using he

end
end IsingStability.Stopped.Susc.Free.Light
