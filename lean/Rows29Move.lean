import Rows29Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L r : ℕ} (hl : 3 ≤ L) (hr : 2*r+1 < L)

include hr
/-- An internal endpoint cannot use the long way around the coordinate cycle. -/
theorem move_inside {x y : PhaseSite d} (hx : x ∈ cube d r) (hy : y ∈ cube d r)
    (k : Fin d × Bool) :
    torusMove (place r hl x) k = place r hl y ↔ phaseMove x k = y := by
  have hcoord (j : Fin d) :
      torusMove (place r hl x) k j = place r hl y j ↔ phaseMove x k j = y j := by
    have ha := place_val hl hr.le hx j
    have hb := place_val hl hr.le hy j
    have hc := abs_le.mp ((cube_mem _).mp hx j)
    have he := abs_le.mp ((cube_mem _).mp hy j)
    by_cases hj : j = k.1
    · subst j
      rw [torusMove,phaseMove,Function.update_self,Function.update_self,Fin.ext_iff]
      unfold coordMove
      split_ifs <;> simp only <;> omega
    · rw [torusMove,phaseMove,Function.update_of_ne hj,Function.update_of_ne hj,Fin.ext_iff]
      omega
  exact (funext_iff.trans (forall_congr' hcoord)).trans funext_iff.symm

variable {S : Finset (PhaseSite d)}

theorem step_mem (hs : S ⊆ cube d r) {x : PhaseSite d} (hx : x ∈ S) (k : Fin d × Bool) :
    torusMove (place r hl x) k ∈ S.image (place r hl) ↔ phaseMove x k ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [(move_inside hl hr (hs hx) (hs hy) k).mp he.symm]
  intro hy
  exact ⟨_,hy,((move_inside hl hr (hs hx) (hs hy) k).mpr rfl).symm⟩

theorem induced_step (hs : S ⊆ cube d r) (x y : ↥S) :
    place r hl y.val ∈ torusNbr (place r hl x.val) ↔ (x,y) ∈ bonds S := by
  rw [torusNbr_image hl,Finset.mem_image,bonds_mem]
  simp only [Finset.mem_univ,true_and,move_inside hl hr (hs x.property) (hs y.property)]

end
end IsingStability.Stopped.Susc.Free.SL
