import Sharp29Base

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V] [DecidableEq V]
def wt (t : ℝ) (A : Finset L) := t^A.card * cnt p q A

theorem wt_nn {t : ℝ} (ht : 0 ≤ t) (A : Finset L) : 0 ≤ wt p q t A :=
  mul_nonneg (pow_nonneg ht _) (cnt_pos p q A).le

variable [DecidableEq L]
theorem cnt_insert (A : Finset L) (e : L) :
    cnt p q (insert e A) = (1 + link p q (p e) (q e) A) / 2 * cnt p q A := by
  rw [div_mul_eq_mul_div, add_mul, one_mul,← spin_pair, eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  unfold cnt spinSum
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : Sat p q (insert e A) x ↔ x (p e) = x (q e) ∧ Sat p q A x := by simp [Sat]
  by_cases h : x (p e) = x (q e)
  · simp only [he,h,true_and,sgn_one h]
    split <;> norm_num
  simp only [he,h,false_and,↓reduceIte,sgn_neg h]
  split <;> norm_num

theorem cnt_mono_factor {A B : Finset L} (h : A ⊆ B) (D : Finset L) :
    cnt p q (D ∪ A) * cnt p q B ≤ cnt p q A * cnt p q (D ∪ B) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [Finset.insert_union,Finset.insert_union,cnt_insert,cnt_insert,mul_assoc,
      mul_left_comm (cnt p q A)]
    have hm := link_mono p q (p i) (q i) (show D ∪ A ⊆ D ∪ B from Finset.union_subset_union_right h)
    have hx := link_nn p q (p i) (q i) (D ∪ B)
    exact mul_le_mul (by linarith only [hm]) ih
      (mul_nonneg (cnt_pos _ _ _).le (cnt_pos _ _ _).le) (by positivity)

theorem wt_super {t : ℝ} (ht : 0 ≤ t) (A B : Finset L) :
    wt p q t A * wt p q t B ≤ wt p q t (A ∩ B) * wt p q t (A ∪ B) := by
  have hh := cnt_mono_factor p q (Finset.inter_subset_right (s₁ := A) (s₂ := B)) A
  rw [Finset.union_eq_left.mpr Finset.inter_subset_left] at hh
  unfold wt
  rw [mul_mul_mul_comm, mul_mul_mul_comm (t^(A ∩ B).card), ← pow_add, ← pow_add,
    Nat.add_comm (A ∩ B).card, Finset.card_union_add_card_inter]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end
end IsingStability.Stopped.Susc.Free.SL.FK
