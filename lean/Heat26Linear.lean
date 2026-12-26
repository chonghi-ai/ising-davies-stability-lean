import Heat26Variance

/-! # Weighted susceptibility inequality and the corrected block bound -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

theorem linear_second (w : TorusSite d L → ℝ) :
    ∑ x, gibbsProb J 0 β x * (linearSpin w x)^2 =
      ∑ i, ∑ j, w i * w j * corr J β i j := by
  simp only [linearSpin,pow_two,Finset.sum_mul,Finset.mul_sum,corr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

include hl

theorem linear_energy (w : TorusSite d L → ℝ) :
    energy J β (linearSpin w) =
      ∑ i, (w i)^2 * (1 - ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  have he := site_variance hl J β i
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,gibbsProb_sum] at he
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [linear_jump]
  ring

theorem linear_bound (w : TorusSite d L → ℝ) :
    mswSpectralGap d L (β*J) * (∑ i, ∑ j, w i * w j * corr J β i j) +
      (∑ i, (w i)^2 * ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) ≤ ∑ i, (w i)^2 := by
  have he := poincare hl J β (linearSpin w) (linear_mean J β w)
  rw [linear_second,linear_energy hl] at he
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at he
  exact le_sub_iff_add_le.mp he

theorem corrected_block (A : Finset (TorusSite d L)) :
    mswSpectralGap d L (β*J) * second J β A +
      (∑ i ∈ A, ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) ≤ A.card := by
  rw [second_eq]
  simpa only [ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,ite_pow,
    one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] using linear_bound hl J β (fun i : TorusSite d L =>
      if i ∈ A then (1:ℝ) else 0)

end Susc
end
end IsingStability.Stopped
