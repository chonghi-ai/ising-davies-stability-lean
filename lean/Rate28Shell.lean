import Cut27Linear

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free Free.SL
variable {d L r : ℕ} {J β K W : ℝ}

theorem shell_far (hl : 3 ≤ L) (hr : 2*(r+1)+1 ≤ L)
    {z : PhaseSite d} (hz : z ∈ shell d r) :
    r+1 ≤ torusDepth (place (r+1) hl 0) (place (r+1) hl z) := by
  obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hz
  rw [cube_mem] at hout
  push Not at hout
  obtain ⟨k,hk⟩ := hout
  have h0 : (0 : PhaseSite d) ∈ cube d (r+1) := (cube_mem _).mpr (by simp; intro; omega)
  have h₁ := place_val hl hr h0 k
  have h₂ := place_val hl hr hin k
  have h₃ := abs_le.mp ((cube_mem z).mp hin k)
  simp only [Pi.zero_apply] at h₁
  rw [← not_le, abs_le] at hk
  unfold torusDepth
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    coordDist (place (r+1) hl 0 i) (place (r+1) hl z i)) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ k))
  unfold coordDist coordGap
  omega

theorem shell_card (d : ℕ) (hl : 3 ≤ L) (hr : 2*(r+1)+1 ≤ L) :
    (shell d r).card ≤ L^d := by
  have he : (shell d r) ⊆ cube d (r+1) := Finset.sdiff_subset
  have hu := Finset.card_le_card (Finset.subset_univ ((cube d (r+1)).image (place (r+1) hl)))
  rw [Finset.card_image_of_injOn (place_inj d hl hr), Finset.card_univ, torusSite_card] at hu
  exact (Finset.card_le_card he).trans hu

theorem distant (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W) (hw : W ≤ d)
    (hl : 3 ≤ L) (hr : 2*(r+1)+1 ≤ L) :
    ∃ i j : TorusSite d L, r+1 ≤ torusDepth i j ∧ 1 ≤ d * (L:ℝ)^d * corr J β i j := by
  have hp := charged_pos hK h
  have hn : (shell d r).Nonempty := by
    by_contra hs
    have ha := h r
    norm_num [Finset.not_nonempty_iff_eq_empty.mp hs] at ha
  let F := fun z : PhaseSite d => finiteCorr K (cube d (r+1)) 0 z
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image _ F hn
  refine ⟨_,_,shell_far hl hr hz,?_⟩
  have hc : ((shell d r).card : ℝ) ≤ (L:ℝ)^d := by exact_mod_cast shell_card d hl hr
  have hsum := Finset.sum_le_sum hmax
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine (h r).trans ((mul_le_mul_of_nonneg_left hsum hp.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul hw hc (Nat.cast_nonneg _) (hp.le.trans hw))
    ((finiteCorr_coupling hK hk _ _ _).trans (cube_periodic (hK.trans hk) hl hr _ _))
    (finiteCorr_nonneg hK _ _ _) (by positivity)

end
end IsingStability.Stopped.Susc.Rate
