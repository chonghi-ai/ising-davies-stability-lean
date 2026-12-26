import TransverseLocal
import ZeroBathLabel

/-! # Exactly two centre signs times the number of possible neighbour counts -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L) (hL : 3 ≤ L) (hJ : 0 < J)

def coverLabelKey (z : Bool × Fin (2*d+1)) : Bool × ℝ :=
  (z.1,J*(2*(z.2.val:ℝ)-(↑(2*d):ℝ))+h)

include hJ in
theorem coverLabelKey_inj : Function.Injective (coverLabelKey (d := d) J h) := by
  intro a b hab
  simp only [coverLabelKey, Prod.mk.injEq,add_left_inj,
    mul_right_inj' hJ.ne',sub_left_inj,mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
    Nat.cast_inj] at hab
  exact Prod.ext hab.1 (Fin.ext hab.2)

include hL
theorem coverLabel_realise (z : Bool × Fin (2*d+1)) :
    ∃ σ : Spin (TorusSite d L), zeroBathLabel J h i σ = coverLabelKey J h z := by
  obtain ⟨σ,hs,hc⟩ := Weighted.plusCount_with_spin (torusNbr i) i (torusNbr_loopless hL i)
    z.1 (n := z.2.val) (by rw [torusNbr_card hL]; exact Nat.le_of_lt_succ z.2.isLt)
  exact ⟨σ,by simp only [zeroBathLabel,coverLabelKey,graphField,plusCount_spinSign,
    hs,hc,torusNbr_card hL]⟩

theorem coverLabel_range : Set.range (zeroBathLabel J h i) =
    Set.range (coverLabelKey (d := d) J h) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,rfl⟩
    have hbound : plusCount (torusNbr i) σ ≤ 2*d :=
      (Finset.card_filter_le _ _).trans (torusNbr_card hL i).le
    refine ⟨(σ i,⟨_,Nat.lt_succ_of_le hbound⟩),?_⟩
    simp only [coverLabelKey,zeroBathLabel,graphField,plusCount_spinSign,torusNbr_card hL]
  rintro _ ⟨z,rfl⟩
  exact coverLabel_realise J h i hL z

include hJ
theorem coverLabel_reps :
    ∃ reps : Bool × Fin (2*d+1) → Spin (TorusSite d L),
      Function.Injective (zeroBathLabel J h i ∘ reps) := by
  choose reps he using coverLabel_realise J h i hL
  exact ⟨reps,fun a b hab => coverLabelKey_inj J h hJ ((he a).symm.trans (hab.trans (he b)))⟩

theorem coverLabel_card : (Finset.univ.image (zeroBathLabel J h i)).card = 2*(2*d+1) := by
  have he : Finset.univ.image (zeroBathLabel J h i) =
      Finset.univ.image (coverLabelKey (d := d) J h) := by
    ext x
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using
      (Set.ext_iff.mp (coverLabel_range J h i hL) x)
  rw [he,Finset.card_image_of_injective _ (coverLabelKey_inj J h hJ)]
  simp

end
end IsingStability.Stopped
