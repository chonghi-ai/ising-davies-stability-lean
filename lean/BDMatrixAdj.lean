import FrozenBoundary

/-! # Induced adjacency quadratic estimates for the normalized log-Sobolev matrix -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J : ℝ) (I : Finset (TorusSite d L))

def bdAdj : Matrix ↥I ↥I ℝ :=
  Matrix.of fun i j => if j.val ∈ torusNbr i.val then 1 else 0

theorem bdAdj_symm (i j : ↥I) : bdAdj I i j = bdAdj I j i := by
  simp only [bdAdj,Matrix.of_apply,torusNbr_symm i.val j.val]

theorem bdAdj_row (i : ↥I) (f : TorusSite d L → ℝ) :
    (∑ j, bdAdj I i j * f j.val) = ∑ k ∈ torusNbr i.val ∩ I, f k := by
  simp only [bdAdj, Matrix.of_apply, ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j.val) (fun j hj =>
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,j.property⟩)
    (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨hn,hk⟩ := Finset.mem_inter.mp hk
  exact ⟨⟨k,hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩

theorem bdAdj_row_le (hl : 3 ≤ L) (i : ↥I) : ∑ j, bdAdj I i j ≤ 2 * d := by
  have he := bdAdj_row I i (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at he
  rw [he]
  have hc := Finset.card_le_card (show torusNbr i.val ∩ I ⊆ torusNbr i.val from Finset.inter_subset_left)
  rw [torusNbr_card hl] at hc
  exact_mod_cast hc

theorem bdAdj_quadratic (hl : 3 ≤ L) (x : ↥I → ℝ) :
    |x ⬝ᵥ (bdAdj I).mulVec x| ≤ (2 * d : ℝ) * (x ⬝ᵥ x) := by
  let S := fun i j => bdAdj I i j * (x i)^2
  have he : ∑ i, ∑ j, S i j ≤ (2 * d : ℝ) * (x ⬝ᵥ x) := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [S]
    rw [← Finset.sum_mul,sq]
    exact mul_le_mul_of_nonneg_right (bdAdj_row_le I hl i) (mul_self_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, (S i j + S j i) / 2 := by
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      dsimp [S]
      rw [bdAdj_symm I j i]
      by_cases h : j.val ∈ torusNbr i.val
      · simp only [bdAdj, Matrix.of_apply,ite_eq_left h,one_mul]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + x j)],
          by nlinarith [sq_nonneg (x i - x j)]⟩
      simp [bdAdj,h]
    _ = ∑ i, ∑ j, S i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => S j i),add_self_div_two]
    _ ≤ _ := he

end
end IsingStability.Stopped

