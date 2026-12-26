import Geo30Charge

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L m j a : ℕ} {p : ℝ}

theorem one_rate {k : ℝ} (hk : 16 ≤ k) :
    (1-1/k)/(1-2*(1/k)) * (k+1) ≤ k * Real.exp (3/k) := by
  have hp : 0 < k := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (3/k)) hp.le)
  have h1 : 0 < k-2 := by linarith
  have ht : (1-1/k)/(1-2*(1/k)) = (k-1)/(k-2) := by
    field_simp
  rw [ht]
  field_simp
  linarith

theorem mean {V : Type} [DecidableEq V] {I : Finset V} {X Y : ℕ → Finset V}
    {A c : ℝ} {W : V → ℝ} {h : ℕ} (hk : 16 ≤ h) (hc : 0 < c) (hw : ∀ x, 0 ≤ W x)
    (hD : ∀ i < h, Disjoint (X i) (Y i))
    (hU : ∀ i k, i < k → k < h → ∀ x ∈ I, x ∉ X i → x ∉ Y i → x ∉ X k → x ∉ Y k → False)
    (hA : ∀ i < h, A ≤ ((1-1/(h:ℝ))/(1-2*(1/(h:ℝ))))*c*
      ((∑ x ∈ I \ X i, W x)+(∑ x ∈ I \ Y i, W x))) :
    A ≤ Real.exp (3/(h:ℝ)) * c * ∑ x ∈ I, W x := by
  have h16 : 16 ≤ (h:ℝ) := by exact_mod_cast hk
  have hp : 0 < (h:ℝ) := by linarith
  have hq : 1/(h:ℝ) < 1/2 := by rw [div_lt_div_iff₀ hp (by norm_num)]; linarith
  have hS := Finset.sum_le_sum (s := Finset.range h) (fun i hi => hA i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at hS
  apply le_of_mul_le_mul_left _ hp
  refine hS.trans ((mul_le_mul_of_nonneg_left (load hw hD hU)
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) hc.le)).trans ?_)
  have hn := Finset.sum_nonneg (s := I) (fun x _ => hw x)
  convert mul_le_mul_of_nonneg_right (one_rate h16) (mul_nonneg hc.le hn) using 1 <;> ring

end
end IsingStability.Stopped.Geo
