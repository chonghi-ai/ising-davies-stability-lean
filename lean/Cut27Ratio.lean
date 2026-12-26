import Cut27Expand

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {V L : Type} [Fintype V] [DecidableEq V] (p q : L → V)

theorem numerator (K : ℝ) (H : Finset L) (a b : V) :
    (∑ x, (spinSign (x a) * spinSign (x b)) * Real.exp (logWt p q K H x)) =
    (Real.cosh K ^ H.card * (Fintype.card (Spin V) : ℝ)) * Z p q (Real.tanh K) H a b := by
  classical
  simp only [weight_expand,Finset.mul_sum]
  rw [Finset.sum_comm,Z,sector,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  calc
    _ = (Real.cosh K ^ H.card * Real.tanh K ^ A.card) *
        ∑ x, (spinSign (x a) * spinSign (x b)) * char p q A x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [orthogonal]; split_ifs <;> ring

theorem partition (K : ℝ) (H : Finset L) (a : V) :
    (∑ x, Real.exp (logWt p q K H x)) =
    (Real.cosh K ^ H.card * (Fintype.card (Spin V) : ℝ)) * Z p q (Real.tanh K) H a a := by
  rw [←numerator]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : x a <;> norm_num [spinSign]

theorem Z_pos (K : ℝ) (H : Finset L) (a : V) :
    0 < Z p q (Real.tanh K) H a a := by
  have hp := Finset.sum_pos (s := Finset.univ)
    (fun x _ => Real.exp_pos (logWt p q K H x)) Finset.univ_nonempty
  rw [partition p q K H a] at hp
  have hc := Real.cosh_pos K
  exact pos_of_mul_pos_right hp (by positivity)

theorem high_temperature (K : ℝ) (H : Finset L) (a b w : V) :
    corr p q K H a b = Z p q (Real.tanh K) H a b / Z p q (Real.tanh K) H w w := by
  rw [corr,numerator,partition p q K H w]
  have hc := Real.cosh_pos K
  exact mul_div_mul_left _ _ (by positivity)

end
end IsingStability.Stopped.Susc.Free.SL
