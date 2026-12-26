import Cut27Slot

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d N r : ℕ} {e : Label d N}

def faces (r : ℕ) (z : PhaseSite d) : Finset (Fin d) :=
  Finset.univ.filter (fun j => |z j| = ((r+1:ℕ):ℤ))

def faceSum (d r : ℕ) (f : PhaseSite d → ℝ) :=
  ∑ z ∈ shell d r, ((faces r z).card : ℝ) * f z

theorem face_count (hr : r+2 ≤ N) {f : PhaseSite d → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ e ∈ cross d N (r+1), f (slot (r+1) e).1 ≤ faceSum d r f := by
  let W := (shell d r) ×ˢ (Finset.univ : Finset (Fin d))
  let T := W.filter (fun z => |z.1 z.2| = ((r+1:ℕ):ℤ))
  have ht : (cross d N (r+1)).image (slot (r+1)) ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg,he,_⟩ := cross_info hr hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg,Finset.mem_univ _⟩,he⟩
  calc
    _ = ∑ z ∈ (cross d N (r+1)).image (slot (r+1)), f z.1 :=
        (Finset.sum_image (f := fun z => f z.1) (slot_injective d hr)).symm
    _ ≤ ∑ z ∈ T, f z.1 := Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => hf _
    _ = faceSum d r f := by
      rw [show T = _ from rfl,Finset.sum_filter]
      unfold W
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (∑ j : Fin d, if |z j| = ((r+1:ℕ):ℤ) then f z else 0) = _
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl

theorem face_bound {f : PhaseSite d → ℝ} (hf : ∀ x, 0 ≤ f x) (r : ℕ) :
    faceSum d r f ≤ (d:ℝ) * ∑ z ∈ shell d r, f z := by
  rw [faceSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (hf z)
  exact_mod_cast (Finset.card_le_univ (faces r z)).trans (Fintype.card_fin d).le

theorem cross_vertices (hr : r+2 ≤ N) (he : e ∈ cross d N (r+1)) :
    ∃ u v : ↥(cube d N), left (r+1) e = some u ∧ right (r+1) e = some v ∧
      u.val = (slot (r+1) e).1 ∧ u.val ∈ cube d (r+1) ∧ v.val ∈ cube d (r+2) := by
  have h := (cross_step hr he).1
  let v : ↥(cube d N) := ⟨_,h⟩
  have hv : q0 e = some v := dite_eq_left h
  rcases (Finset.mem_filter.mp he).2 with ⟨hi,_⟩|⟨ho,hi⟩
  · refine ⟨e.1,v,?_,?_,?_,hi,move_cube hi e.2⟩ <;> simp only [left,right,slot,ite_eq_left hi,hv,p0]
  have hu := move_cube hi (e.2.1,!e.2.2)
  rw [undo_step e.1.val e.2.1 e.2.2] at hu
  refine ⟨v,e.1,?_,?_,?_,hi,hu⟩ <;> simp only [left,right,slot,ite_eq_right ho,hv,p0,v]

end
end IsingStability.Stopped.Susc.Free.SL
