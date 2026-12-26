import Sharp29Disintegrate
import Sharp29Cov
import Sharp29Calc

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V] [DecidableEq V] [DecidableEq L]
variable (H : Finset L) (a b : V) {K c : ℝ}

theorem bonus_total (hk : 0 ≤ K)
    (hs : ∀ S : Finset V, a ∈ S → b ∉ S → c ≤ cost p q K H a S) :
    c * (1 - corr p q K H a b) * mass p q (act K) H ≤
      ∑ e ∈ H, ∑ A ∈ H.powerset, bonus p q a b (p e) (q e) A * wt p q (act K) A := by
  have hc : (1 - corr p q K H a b) * mass p q (act K) H =
      ∑ A ∈ H.powerset, (1 - link p q a b A) * wt p q (act K) A := by
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,link_eq]
    rfl
  rw [mul_assoc,hc,←fiber_sum p q H b, Finset.mul_sum]
  have he (e : L) := fiber_sum p q H b
    (fun A => bonus p q a b (p e) (q e) A * wt p q (act K) A)
  simp_rw [← he]
  rw [Finset.sum_comm (s := H)]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hb : b ∈ S
  · have hz : fiber p q H b S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun _ h => zone_ex (Finset.mem_filter.mp h).2 hb
    simp only [hz,Finset.sum_empty,mul_zero,Finset.sum_const_zero,le_refl]
  rw [fiber_bonus p q H a b K S hb,fiber_link]
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_right (hs S ha hb)
      (Finset.sum_nonneg fun _ _ => wt_nn _ _ (act_nn hk) _)
  simp

theorem derivative (hk : 0 ≤ K)
    (hs : ∀ S : Finset V, a ∈ S → b ∉ S → c ≤ cost p q K H a S) :
    ∃ r, HasDerivAt (fun t => corr p q t H a b) r K ∧ c * (1 - corr p q K H a b) ≤ r := by
  refine ⟨_,corr_deriv p q H a b K,?_⟩
  apply le_of_mul_le_mul_right _ (mass_pos p q H K)
  rw [Finset.sum_mul]
  apply (bonus_total p q H a b hk hs).trans
  exact Finset.sum_le_sum fun e _ => covariance p q H a b (p e) (q e) hk

theorem derivative_sep (hk : 0 ≤ K) (hs : sep p q K H a b) :
    ∃ r, HasDerivAt (fun t => corr p q t H a b) r K ∧ 1 - corr p q K H a b ≤ r := by
  simpa only [one_mul] using derivative p q H a b hk (c := 1) hs

end
end IsingStability.Stopped.Susc.Free.SL.FK
