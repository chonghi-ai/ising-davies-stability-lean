import Sharp29Pivotal
import Sharp29Four

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V] [DecidableEq V] [DecidableEq L]
variable (H : Finset L) (a b i j : V) {K : ℝ}

theorem linked (hk : 0 ≤ K) :
    corr p q K H a b * corr p q K H i j * mass p q (act K) H ≤
      ∑ A ∈ H.powerset, link p q a b A * link p q i j A * wt p q (act K) A := by
  have ht := act_nn hk
  have hh := assoc H (wt p q (act K)) (link p q a b) (link p q i j)
    (wt_nn _ _ ht) (link_nn _ _ _ _) (link_nn _ _ _ _)
    (link_mono _ _ _ _) (link_mono _ _ _ _) (wt_super _ _ ht)
  rw [link_eq,link_eq] at hh
  apply le_of_mul_le_mul_left _ (mass_pos p q H K)
  exact le_trans (le_of_eq (by ring)) hh

theorem covariance (hk : 0 ≤ K) :
    ∑ A ∈ H.powerset, bonus p q a b i j A * wt p q (act K) A ≤
      (obs p q K H (fun x => sgn a b x * sgn i j x) / (∑ x, Real.exp (logWt p q K H x)) -
        corr p q K H a b * corr p q K H i j) * mass p q (act K) H := by
  rw [obs_eq,norm_eq,mul_div_mul_left _ _ (by positivity : (Real.exp (-K))^H.card ≠ 0),
    sub_mul,div_mul_cancel₀ _ (mass_pos p q H K).ne',le_sub_iff_add_le,add_comm]
  apply le_trans (add_le_add_left (linked p q H a b i j hk) _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ => ?_
  have hp := act_nn hk
  apply le_trans _ (mul_le_mul_of_nonneg_left (quad p q a b i j A)
    (show 0 ≤ act K ^ A.card by positivity))
  unfold wt
  exact le_of_eq (by ring)

end
end IsingStability.Stopped.Susc.Free.SL.FK
