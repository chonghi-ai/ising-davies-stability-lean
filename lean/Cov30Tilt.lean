import Cov30Swing

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Wing
variable {V : Type} [Fintype V] [DecidableEq V] (μ ν : Spin V → ℝ) (z : Spin V) (i j : V)
variable {q R D : ℝ}

theorem hit_lower (hμ : ∀ x, 0 ≤ μ x) : 0 ≤ two μ z i j :=
  Finset.sum_nonneg fun x _ => by unfold hit; split_ifs <;> simp [hμ]

theorem hit_law (hμ : ∀ x, 0 ≤ μ x) : 0 ≤ one μ z i :=
  Finset.sum_nonneg fun x _ => by unfold hit; split_ifs <;> simp [hμ]

theorem tilted (hh : ∀ x, D * ν x = μ x * (1+(q-1)*hit z i x)) :
    D * one ν z i = q * one μ z i ∧
    D * one ν z j = one μ z j + (q-1)*two μ z i j ∧
    D * two ν z i j = q * two μ z i j := by
  simp only [one,two,Finset.mul_sum,← mul_assoc D,hh,← Finset.sum_add_distrib]
  refine ⟨Finset.sum_congr rfl fun x _ => ?_, Finset.sum_congr rfl fun x _ => ?_,
    Finset.sum_congr rfl fun x _ => ?_⟩
  all_goals unfold hit; split_ifs <;> ring

theorem tilt_estimate (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hs : ∑ x, ν x = 1) (hr : 0 ≤ R) (hq : 0 < q) (hd : 0 < D)
    (he : D = 1+(q-1)*one μ z i)
    (hh : ∀ x, D * ν x = μ x * (1+(q-1)*hit z i x))
    (hc : 0 ≤ spinCov ν i j ∧ spinCov ν i j ≤ (1-(mean ν j)^2)*R) :
    q * |two μ z i j - one μ z i * one μ z j| ≤
      (one μ z j + q*two μ z i j) * (1+q*one μ z i) * R := by
  obtain ⟨ha,hb,hdc⟩ := tilted μ ν z i j hh
  have h₁ : D^2 * (two ν z i j - one ν z i * one ν z j) =
      q * (two μ z i j - one μ z i * one μ z j) := by
    calc
      _ = D * (D * two ν z i j) - (D * one ν z i) * (D * one ν z j) := by ring
      _ = _ := by rw [ha,hb,hdc,he];ring
  have hu := hit_bound ν z i j hs hc
  have hv := hit_law ν z j hν
  have ht : |two ν z i j - one ν z i * one ν z j| ≤ one ν z j * R :=
    hu.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv (sub_le_self _ hv)) hr)
  have hg : D * one ν z j ≤ one μ z j + q*two μ z i j := by
    rw [hb];linarith only [hit_lower μ z i j hμ]
  have hk : D ≤ 1+q*one μ z i := by rw [he];linarith only [hit_law μ z i hμ]
  calc
    _ = D^2 * |two ν z i j - one ν z i * one ν z j| := by
      rw [← abs_of_pos hq,← abs_mul,← h₁,abs_mul,abs_of_pos (sq_pos_of_pos hd)]
    _ ≤ D^2 * (one ν z j * R) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = (D * one ν z j) * D * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hg hk hd.le ((mul_nonneg hd.le hv).trans hg)) hr

end
end IsingStability.Stopped.DSS
