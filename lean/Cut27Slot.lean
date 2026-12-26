import Cut27Face

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d N r : ℕ} {e : Label d N}

/-- The boundary site and the axis already determine the outgoing edge. -/
def slot (s : ℕ) (e : Label d N) : PhaseSite d × Fin d :=
  (if e.1.val ∈ cube d s then e.1.val else phaseMove e.1.val e.2,e.2.1)

def sourceOf (s : ℕ) (z : PhaseSite d × Fin d) : PhaseSite d :=
  if z.1 z.2 = (s:ℤ) then z.1 else phaseMove z.1 (z.2,false)

theorem cross_step (hr : r+1 ≤ N) (he : e ∈ cross d N r) :
    phaseMove e.1.val e.2 ∈ cube d N ∧ e.2.2 = true := by
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp he
  have hv : phaseMove e.1.val e.2 ∈ cube d N := by
    rcases h' with ⟨hu,_⟩|⟨_,hu⟩
    · exact cube_sub d hr (move_cube hu _)
    exact cube_sub d (by omega) hu
  exact ⟨hv,((H_mem e).mp h).resolve_right (not_not.mpr hv)⟩

theorem cross_info (hr : r+2 ≤ N) (he : e ∈ cross d N (r+1)) :
    (slot (r+1) e).1 ∈ shell d r ∧
    |(slot (r+1) e).1 (slot (r+1) e).2| = ((r+1:ℕ):ℤ) ∧
    sourceOf (r+1) (slot (r+1) e) = e.1.val := by
  obtain ⟨_,ht⟩ := cross_step hr he
  obtain ⟨⟨x,hx⟩,j,b⟩ := e
  change b = true at ht
  subst b
  have hg := (Finset.mem_filter.mp he).2
  change (x ∈ cube d (r+1) ∧ phaseMove x (j,true) ∉ cube d (r+1)) ∨
    (x ∉ cube d (r+1) ∧ phaseMove x (j,true) ∈ cube d (r+1)) at hg
  rcases hg with ⟨hi,ho⟩ | ⟨ho,hi⟩
  · have hu : x j = ((r+1:ℕ):ℤ) := move_out hi ho
    have hn : x ∉ cube d r := fun h => ho (move_cube h _)
    simp only [sourceOf,slot,ite_eq_left hi,hu,abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨Finset.mem_sdiff.mpr ⟨hi,hn⟩,by trivial,by trivial⟩
  have heq : phaseMove (phaseMove x (j,true)) (j,false) = x := undo_step x j true
  have ho' : phaseMove (phaseMove x (j,true)) (j,false) ∉ cube d (r+1) := by rwa [heq]
  have hu : phaseMove x (j,true) j = -((r+1:ℕ):ℤ) := move_out hi ho'
  have hn : phaseMove x (j,true) ∉ cube d r := fun h => ho' (move_cube h _)
  have hh : -((r+1:ℕ):ℤ) ≠ ((r+1:ℕ):ℤ) := by omega
  simp only [sourceOf,slot,ite_eq_right ho,hu,abs_neg,abs_of_nonneg (Int.natCast_nonneg _),
    ite_eq_right hh]
  exact ⟨Finset.mem_sdiff.mpr ⟨hi,hn⟩,by trivial,heq⟩

theorem slot_injective (d : ℕ) (hr : r+2 ≤ N) :
    Set.InjOn (slot (d := d) (N := N) (r+1)) ↑(cross d N (r+1)) := by
  intro e he f hf hef
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (congrArg Prod.snd hef) ?_)
  · rw [←(cross_info hr he).2.2,←(cross_info hr hf).2.2,hef]
  exact (cross_step hr he).2.trans (cross_step hr hf).2.symm

end
end IsingStability.Stopped.Susc.Free.SL
