import Cut27Term

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d N n r : ℕ} {J β : ℝ}

theorem cut_faces (hJ : 0 ≤ J) (hb : 0 ≤ β) (hn : n+(r+2) ≤ N) (d : ℕ) :
    boxPlus d J β N ≤ (Real.tanh (β*J) *
      faceSum d r (finiteCorr (β*J) (cube d (r+1)) 0)) * boxPlus d J β n :=
  (cut_cross hJ hb hn d).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (face_count (by omega : r+2 ≤ N)
      (finiteCorr_nonneg (mul_nonneg hb hJ) _ 0)) (tanh_bounds (mul_nonneg hb hJ)).1)
    (boxPlus_nonneg hJ hb d n))

theorem cut_strong (hJ : 0 ≤ J) (hb : 0 ≤ β) (d r n : ℕ) :
    boxPlus d J β (n+(r+2)) ≤ ((d:ℝ) * Real.tanh (β*J) *
      ∑ z ∈ shell d r, finiteCorr (β*J) (cube d (r+1)) 0 z) * boxPlus d J β n := by
  rw [mul_comm (d:ℝ),mul_assoc (Real.tanh _)]
  exact (cut_faces hJ hb le_rfl d).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (face_bound (finiteCorr_nonneg (mul_nonneg hb hJ) _ 0) r)
      (tanh_bounds (mul_nonneg hb hJ)).1) (boxPlus_nonneg hJ hb d n))

/-- The literal finite inequality in Free26Shell, now with no phase hypothesis. -/
theorem cut (hJ : 0 ≤ J) (hb : 0 ≤ β) : Cut d J β := by
  intro r n
  refine (cut_strong hJ hb d r n).trans
    (mul_le_mul_of_nonneg_right ?_ (boxPlus_nonneg hJ hb d n))
  have hk := mul_nonneg hb hJ
  unfold flux
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => finiteCorr_nonneg hk _ _ _)
  exact (mul_le_mul_of_nonneg_left (tanh_bounds hk).2 (Nat.cast_nonneg d)).trans
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) hk)

end
end IsingStability.Stopped.Susc.Free.SL
