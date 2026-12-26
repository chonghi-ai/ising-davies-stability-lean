import Rate28Defs

/-! # The finite Gibbs pairing and its induced norm -/
set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section
variable {d L : ℕ} (J β : ℝ)

theorem ip_symm (f g : Obs d L) : ip J β f g = ip J β g f :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem ip_left_add (f g h : Obs d L) :
    ip J β (f+g) h = ip J β f h + ip J β g h := by
  simp only [ip, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem ip_left_sub (f g h : Obs d L) :
    ip J β (f-g) h = ip J β f h - ip J β g h := by
  simp only [ip, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem ip_left_smul (a : ℝ) (f g : Obs d L) :
    ip J β (a • f) g = a * ip J β f g := by
  rw [ip, ip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ip_right_add (f g h : Obs d L) :
    ip J β f (g+h) = ip J β f g + ip J β f h := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_right_sub (f g h : Obs d L) :
    ip J β f (g-h) = ip J β f g - ip J β f h := by
  simp only [ip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ip_right_smul (a : ℝ) (f g : Obs d L) :
    ip J β f (a • g) = a * ip J β f g := by
  rw [ip_symm, ip_left_smul, ip_symm J β g f]

theorem ip_zero_left (f : Obs d L) : ip J β 0 f = 0 := by simp [ip]

theorem ip_zero_right (f : Obs d L) : ip J β f 0 = 0 := by simp [ip]

theorem ip_diag (f : Obs d L) :
    ip J β f f = ∑ x, gibbsProb J 0 β x * f x ^ 2 := by
  simp only [ip, mul_assoc, sq]

theorem ip_nonneg (f : Obs d L) : 0 ≤ ip J β f f := by
  rw [ip_diag]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (gibbsProb_pos _ _ _ x).le (sq_nonneg _)

theorem ip_cauchy (f g : Obs d L) :
    ip J β f g ^ 2 ≤ ip J β f f * ip J β g g := by
  simp only [ip, ← embed_dot]
  simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (embed J β f) (embed J β g)

theorem centered_zero (d L : ℕ) (J β : ℝ) : Centered J β (0 : Obs d L) := by
  simp [Centered]

theorem centered_add {J β : ℝ} {f g : Obs d L} (hf : Centered J β f) (hg : Centered J β g) :
    Centered J β (f+g) := by
  unfold Centered at *
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf, hg, add_zero]

theorem centered_sub {J β : ℝ} {f g : Obs d L} (hf : Centered J β f) (hg : Centered J β g) :
    Centered J β (f-g) := by
  unfold Centered at *
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hf, hg, sub_zero]

theorem centered_smul {J β : ℝ} {f : Obs d L} (a : ℝ) (hf : Centered J β f) :
    Centered J β (a • f) := by
  unfold Centered at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hf, mul_zero]

def len (f : Obs d L) : ℝ := Real.sqrt (ip J β f f)

theorem len_nonneg (f : Obs d L) : 0 ≤ len J β f := Real.sqrt_nonneg _

theorem len_sq (f : Obs d L) : len J β f ^ 2 = ip J β f f :=
  Real.sq_sqrt (ip_nonneg J β f)

theorem len_sub (f g : Obs d L) : len J β (f-g) ≤ len J β f + len J β g := by
  have hp := mul_nonneg (len_nonneg J β f) (len_nonneg J β g)
  have h : -ip J β f g ≤ len J β f * len J β g := by
    apply le_of_sq_le_sq _ hp
    rw [neg_sq, mul_pow, len_sq, len_sq]
    exact ip_cauchy _ _ _ _
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _ _ _) (len_nonneg _ _ _))
  rw [len_sq, ip_left_sub, ip_right_sub, ip_right_sub, ip_symm J β g f, add_sq, len_sq, len_sq]
  linarith

end
end IsingStability.Stopped.Susc.Rate
