import Geo30Plan

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {V : Type} [DecidableEq V] {I : Finset V}
    {W : V → ℝ} {h : ℕ} {X Y : ℕ → Finset V}

theorem sdiff_formula (I B : Finset V) (W : V → ℝ) :
    ∑ x ∈ I \ B, W x = ∑ x ∈ I, if x ∉ B then W x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

theorem duplicate (hD : ∀ i < h, Disjoint (X i) (Y i)) (i : ℕ) (hi : i < h) :
    (∑ x ∈ I \ X i, W x) + (∑ x ∈ I \ Y i, W x) =
    (∑ x ∈ I, W x) + ∑ x ∈ I, if x ∉ X i ∧ x ∉ Y i then W x else 0 := by
  rw [sdiff_formula,sdiff_formula,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hd : x ∈ X i → x ∉ Y i := fun h => Finset.disjoint_left.mp (hD i hi) h
  by_cases x1 : x ∈ X i
  · simp [x1,hd x1]
  by_cases x2 : x ∈ Y i <;> simp [x2,x1]

theorem load (hw : ∀ x, 0 ≤ W x)
    (hD : ∀ i < h, Disjoint (X i) (Y i))
    (hU : ∀ i k, i < k → k < h → ∀ x ∈ I, x ∉ X i → x ∉ Y i → x ∉ X k → x ∉ Y k → False) :
    ∑ i ∈ Finset.range h, ((∑ x ∈ I \ X i, W x) + (∑ x ∈ I \ Y i, W x)) ≤
      (h+1 : ℝ) * ∑ x ∈ I, W x := by
  rw [Finset.sum_congr rfl (fun i hi => duplicate (W := W) (I := I) hD i (Finset.mem_range.mp hi))]
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_comm (s := Finset.range h),add_mul,one_mul]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro x hx
  let F := (Finset.range h).filter fun i => x ∉ X i ∧ x ∉ Y i
  have hf : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi k hk
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hi
    obtain ⟨h4,h5,h6⟩ := Finset.mem_filter.mp hk
    rcases lt_trichotomy i k with h'|h'|h'
    · exact (hU i k h' (Finset.mem_range.mp h4) x hx h2 h3 h5 h6).elim
    · exact h'
    exact (hU k i h' (Finset.mem_range.mp h1) x hx h5 h6 h2 h3).elim
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (hw x) (by exact_mod_cast hf : (F.card:ℝ) ≤ 1)

end
end IsingStability.Stopped.Geo
