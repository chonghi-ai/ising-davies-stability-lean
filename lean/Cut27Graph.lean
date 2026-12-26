import Cut27Ratio
import Switch27Sum

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    {p q : L → V} {A B T : Finset L} {a b : V} {S : V → Prop} {K : ℝ}

/-- A finite cut applied to the correlation of two spins, including the zero coupling. -/
theorem simon_lieb (hK : 0 ≤ K) (ha : S a) (hb : ¬ S b) (he : B ⊆ A)
    (hi : ∀ e ∈ B, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ A, e ∉ B → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    corr p q K A a b ≤ ∑ e ∈ T, Real.tanh K * corr p q K B a (p e) * corr p q K A (q e) b := by
  have h := switch_le (tanh_bounds hK).1 ha hb he hi hx
  have hz := Z_pos p q K A a
  have hw := Z_pos p q K B a
  have heq := div_le_div_of_nonneg_right h (mul_pos hw hz).le
  rw [Finset.sum_div] at heq
  rw [high_temperature p q K A a b a]
  refine le_trans (le_of_eq ?_) (heq.trans (le_of_eq ?_))
  · field_simp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [high_temperature p q K B a (p e) a,high_temperature p q K A (q e) b a]
  ring

end
end IsingStability.Stopped.Susc.Free.SL
