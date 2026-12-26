import Geo30Weight

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L M : ℕ} {I : Finset (TorusSite d L)} {b : ℝ}
    {s : Fin d → ℕ} {j : Fin d}

def child (s : Fin d → ℕ) (j : Fin d) := Function.update s j (3*s j/4)

def cost (M : ℕ) (b : ℝ) (s : Fin d → ℕ) := b * Real.exp (∑ i, weight M (s i))

theorem lengths (hI : ∀ i, Arc I i (s i)) {J : Finset (TorusSite d L)}
    (hs : J ⊆ I) (ha : Arc J j (3*s j/4)) : ∀ i, Arc J i (child s j i) := by
  intro i
  by_cases hii : i = j
  · subst i
    simpa only [child,Function.update_self] using ha
  rw [child,Function.update_of_ne hii]
  exact arc_sub (hI i) hs

theorem shorter (hp : 0 < s j) : (∑ i, child s j i) < ∑ i, s i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ s (Finset.mem_univ j)]
  apply Nat.add_lt_add_of_le_of_lt
  · refine le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))
    rw [child,Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [child,Function.update_self]
  omega

theorem cost_low (hM : 0 < M) (hb : 0 < b) (s : Fin d → ℕ) : b ≤ cost M b s :=
  le_mul_of_one_le_right hb.le (Real.one_le_exp (Finset.sum_nonneg fun _ _ => weight_low hM _))

theorem cost_high (M : ℕ) (hb : 0 < b) (s : Fin d → ℕ) :
    cost M b s ≤ b * Real.exp ((d:ℝ) * (28 / Real.sqrt M)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb.le
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => weight_hi M (s i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using ht

theorem cost_step (hM : 256 ≤ M) (hb : 0 < b) (hm : M ≤ s j) :
    Real.exp (3/((s j).sqrt:ℝ)) * cost M b (child s j) ≤ cost M b s := by
  unfold cost
  rw [mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb.le
  rw [← Finset.sum_erase_add _ (fun i => weight M (child s j i)) (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun i => weight M (s i)) (Finset.mem_univ j),add_left_comm]
  apply add_le_add
  · refine le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))
    rw [child,Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [child,Function.update_self]
  exact weight_drop hM hm

end
end IsingStability.Stopped.Geo
