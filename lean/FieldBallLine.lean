import FieldBallMetric

/-! # In dimension one each endpoint is read by an interior vertex unless R=1

For R≥2 a shortest descending path identifies both neighbours of the first
predecessor. This avoids choosing a signed axis on the cycle.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d L R : ℕ}

theorem fieldLine_neighbors (o x : TorusSite 1 L) (hR : 2 ≤ R)
    (hl : 2*R+3 ≤ L) (hx : torusDepth o x = R) :
    ∃ y ∈ activeSites (geoBall o R), torusNbr y \ activeSites (geoBall o R) = {x} := by
  have hL : 3 ≤ L := by omega
  have hne : x ≠ o := by rintro rfl;rw [torusDepth_self] at hx;omega
  obtain ⟨y,hy,hy'⟩ := torusDepth_down hL o x hne
  have hne' : y ≠ o := by rintro rfl;rw [torusDepth_self] at hy';omega
  obtain ⟨z,hz,hz'⟩ := torusDepth_down hL o y hne'
  have hxz : x ≠ z := by rintro rfl;omega
  have hh : ({x,z} : Finset _) = torusNbr y := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact (torusNbr_symm _ _).mp hy
      · exact hz
    · rw [torusNbr_card hL]
      simp [hxz]
  refine ⟨y,(fieldBall_active o y (by decide) hl).mpr (by omega),?_⟩
  have hxn : x ∉ activeSites (geoBall o R) := by rw [fieldBall_active o x (by decide) hl];omega
  have hzi : z ∈ activeSites (geoBall o R) := (fieldBall_active o z (by decide) hl).mpr (by omega)
  rw [← hh]
  ext v
  by_cases he : v = x
  · simp [he,hxn]
  by_cases hf : v = z
  · simp [hf,Ne.symm hxz,hzi]
  simp [he,hf]

theorem fieldLine_injective (o : TorusSite 1 L) (hR : 2 ≤ R)
    (hl : 2*R+3 ≤ L) (τ υ : Spin (TorusSite 1 L))
    (he : frozenField (activeSites (geoBall o R)) τ =
      frozenField (activeSites (geoBall o R)) υ) :
    ∀ x ∈ geoBall o R \ activeSites (geoBall o R), τ x = υ x := by
  intro x hx
  obtain ⟨y,hy,hh⟩ := fieldLine_neighbors o x hR hl
    ((fieldBall_boundary o x (by decide) hl).mp hx)
  have h := congrFun he ⟨y,hy⟩
  simp only [frozenField,hh,Finset.sum_singleton] at h
  cases ht : τ x <;> cases hv : υ x <;> first | rfl | norm_num [spinSign,ht,hv] at h

theorem fieldLine_radius_one (o : TorusSite 1 L) (hl : 2*1+3 ≤ L) :
    ∃ τ υ : Spin (TorusSite 1 L), frozenField (activeSites (geoBall o 1)) τ =
      frozenField (activeSites (geoBall o 1)) υ ∧
      ∃ y ∈ geoBall o 1 \ activeSites (geoBall o 1), τ y ≠ υ y := by
  have hL : 3 ≤ L := by omega
  let x := torusMove o (0,true)
  let z := torusMove o (0,false)
  have hxz : x ≠ z := by intro h; have := torusMove_inj hL o h; simp at this
  have hx : x ∈ torusNbr o := by
    rw [torusNbr_image hL]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 1),true))
  have hz : z ∈ torusNbr o := by
    rw [torusNbr_image hL]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ ((0 : Fin 1),false))
  have hh : ({x,z} : Finset _) = torusNbr o := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact hx
      · exact hz
    · rw [torusNbr_card hL]
      simp [hxz]
  have hbd (w : TorusSite 1 L) (hw : w ∈ torusNbr o) :
      w ∈ geoBall o 1 \ activeSites (geoBall o 1) := by
    rw [fieldBall_boundary o w (by decide) hl]
    have hne : w ≠ o := by rintro rfl; exact torusNbr_loopless hL _ hw
    obtain ⟨_,_,he⟩ := torusDepth_down hL o w hne
    have hu := torusDepth_step o o w hw
    rw [torusDepth_self] at hu
    omega
  refine ⟨fun w => decide (w = x), fun w => decide (w = z),?_,x,hbd x hx,by simp [hxz]⟩
  funext i
  have hi : i.val = o := by
    by_contra h
    obtain ⟨_,_,he⟩ := torusDepth_down hL o i.val h
    have h' := (fieldBall_active o i.val (by decide) hl).mp i.property
    omega
  have hxn := (Finset.mem_sdiff.mp (hbd x hx)).2
  have hzn := (Finset.mem_sdiff.mp (hbd z hz)).2
  have hn : torusNbr i.val \ activeSites (geoBall o 1) = {x,z} := by
    rw [hi,← hh]
    exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr (by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact hxn
      · exact hzn))
  simp [frozenField,hn,hxz,Ne.symm hxz,add_comm]

end
end IsingStability.Stopped
