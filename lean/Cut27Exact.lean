import Cut27Count

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d N r : ℕ}

theorem face_covered (hr : r+2 ≤ N) (z : PhaseSite d) (hz : z ∈ shell d r)
    (j : Fin d) (hj : |z j| = ((r+1:ℕ):ℤ)) :
    (z,j) ∈ (cross d N (r+1)).image (slot (r+1)) := by
  have hi := (Finset.mem_sdiff.mp hz).1
  by_cases hp : 0 ≤ z j
  · rw [abs_of_nonneg hp] at hj
    have h : phaseMove z (j,true) ∉ cube d (r+1) := by
      intro h
      have he := abs_le.mp ((cube_mem _).mp h j)
      simp only [phaseMove,Function.update_self,↓reduceIte] at he
      omega
    let e : Label d N := (⟨z,cube_sub d (show r+1 ≤ N by omega) hi⟩,j,true)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨(H_mem e).mpr (.inl rfl),
      .inl ⟨hi,h⟩⟩,by simp [slot,e,hi]⟩
  rw [abs_of_neg (lt_of_not_ge hp)] at hj
  let y := phaseMove z (j,false)
  have hy : y ∉ cube d (r+1) := by
    intro h
    have he := abs_le.mp ((cube_mem _).mp h j)
    simp only [y,phaseMove,Function.update_self,Bool.false_eq_true,↓reduceIte] at he
    omega
  have heq : phaseMove y (j,true) = z := undo_step z j false
  let e : Label d N := (⟨y,cube_sub d hr (move_cube hi (j,false))⟩,j,true)
  have ht : phaseMove y (j,true) ∈ cube d (r+1) := by rwa [heq]
  exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨(H_mem e).mpr (.inl rfl),
    .inr ⟨hy,ht⟩⟩,by simp only [slot,e,ite_eq_right hy,heq]⟩

theorem face_exact (hr : r+2 ≤ N) (f : PhaseSite d → ℝ) :
    ∑ e ∈ cross d N (r+1), f (slot (r+1) e).1 = faceSum d r f := by
  have ht : (cross d N (r+1)).image (slot (r+1)) =
      ((shell d r) ×ˢ (Finset.univ : Finset (Fin d))).filter
        (fun z => |z.1 z.2| = ((r+1:ℕ):ℤ)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hg,he,_⟩ := cross_info hr hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg,Finset.mem_univ _⟩,he⟩
    intro hz
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hz
    exact face_covered hr z.1 (Finset.mem_product.mp hu).1 z.2 he
  rw [←Finset.sum_image (f := fun z => f z.1) (slot_injective d hr),ht,Finset.sum_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∑ j : Fin d, if |z j| = ((r+1:ℕ):ℤ) then f z else 0) = _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

end
end IsingStability.Stopped.Susc.Free.SL
