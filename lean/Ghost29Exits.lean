import Ghost29Shape

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL

variable {d N : ℕ}

theorem revLabel_p {e : Label d N} (h : phaseMove e.1.val e.2 ∈ cube d N) :
    p0 (revLabel e h) = q0 e := by
  rw [q0,dite_eq_left h]
  rfl

theorem revLabel_q {e : Label d N} (h : phaseMove e.1.val e.2 ∈ cube d N) :
    q0 (revLabel e h) = p0 e := by
  have hv : phaseMove (revLabel e h).1.val (revLabel e h).2 ∈ cube d N :=
    (revLabel_value h).symm ▸ e.1.property
  rw [q0,dite_eq_left hv]
  exact congrArg some (Subtype.ext (revLabel_value h))

/-- Reversing an internal edge gives the missing orientation.
Every bond that meets the ghost was present, in its outward direction. -/
theorem ghost_orient (f : Vertex d N → Vertex d N → ℝ) (hf : ∀ v, f none v = 0) :
    ∑ e ∈ H d N, (f (p0 e) (q0 e) + f (q0 e) (p0 e)) =
      ∑ e : Label d N, f (p0 e) (q0 e) := by
  let P := (H d N).filter fun e => phaseMove e.1.val e.2 ∈ cube d N
  let M := Finset.univ \ H d N
  have hp (e : Label d N) : e ∈ P ↔
      e.2.2 = true ∧ phaseMove e.1.val e.2 ∈ cube d N := by
    simp only [P,Finset.mem_filter,H_mem]
    tauto
  have hm (e : Label d N) : e ∈ M ↔
      e.2.2 ≠ true ∧ phaseMove e.1.val e.2 ∈ cube d N := by
    simp [M,H_mem]
  have he : (∑ e ∈ P, f (q0 e) (p0 e)) = ∑ e ∈ M, f (p0 e) (q0 e) := by
    refine Finset.sum_bij' (fun e h => revLabel e ((hp e).mp h).2)
      (fun e h => revLabel e ((hm e).mp h).2) ?_ ?_
      (fun _ _ => revLabel_invol _ _) (fun _ _ => revLabel_invol _ _) ?_
    · intro e h
      refine (hm _).mpr ⟨?_,?_⟩
      · simp [revLabel,((hp e).mp h).1]
      rw [revLabel_value]
      exact e.1.property
    · intro e h
      refine (hp _).mpr ⟨?_,?_⟩
      · simpa [revLabel] using ((hm e).mp h).1
      rw [revLabel_value]
      exact e.1.property
    · intro e h
      rw [revLabel_p,revLabel_q]
  have hkeep : (∑ e ∈ P, f (q0 e) (p0 e)) = ∑ e ∈ H d N, f (q0 e) (p0 e) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro e hh hne
    have hno : phaseMove e.1.val e.2 ∉ cube d N := fun h => hne (Finset.mem_filter.mpr ⟨hh,h⟩)
    rw [q0,dite_eq_right hno,hf]
  rw [Finset.sum_add_distrib,← hkeep,he,add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ _)

end Susc.Free.SL

end
end IsingStability.Stopped
