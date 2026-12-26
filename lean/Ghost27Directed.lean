import Ghost27Defs
import Cut27Defs

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

/-- The two orientations of every internal bond in a subcube of the outer box. -/
def directed (d N r : ℕ) : Finset (Label d N) :=
  Finset.univ.filter fun e => e.1.val ∈ cube d r ∧ phaseMove e.1.val e.2 ∈ cube d r

theorem directed_mem (e : Label d N) :
    e ∈ directed d N r ↔ e.1.val ∈ cube d r ∧ phaseMove e.1.val e.2 ∈ cube d r :=
  by simp [directed]

theorem cube_sub (d : ℕ) (hr : r ≤ N) : cube d r ⊆ cube d N := by
  intro x hx
  apply (cube_mem x).mpr
  intro j
  exact ((cube_mem x).mp hx j).trans (by omega)

theorem step_unique (x : PhaseSite d) : Function.Injective (phaseMove x) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  have hj := congrFun h j
  by_cases he : j = k
  · subst k
    cases a <;> cases b <;> first | rfl | norm_num [phaseMove] at hj
  · simp only [phaseMove,Function.update_self,Function.update_of_ne he] at hj
    split at hj <;> omega

theorem undo_step (x : PhaseSite d) (j : Fin d) (a : Bool) :
    phaseMove (phaseMove x (j,a)) (j,!a) = x := by
  cases a <;> simp [phaseMove,Function.update_idem]

def revLabel (e : Label d N) (h : phaseMove e.1.val e.2 ∈ cube d N) : Label d N :=
  (⟨_,h⟩,e.2.1,!e.2.2)

theorem revLabel_value {e : Label d N} (h : phaseMove e.1.val e.2 ∈ cube d N) :
    phaseMove (revLabel e h).1.val (revLabel e h).2 = e.1.val :=
  undo_step e.1.val e.2.1 e.2.2

theorem revLabel_invol {e : Label d N} (h : phaseMove e.1.val e.2 ∈ cube d N)
    (h' : phaseMove (revLabel e h).1.val (revLabel e h).2 ∈ cube d N) :
    revLabel (revLabel e h) h' = e := by
  apply Prod.ext
  · exact Subtype.ext (revLabel_value h)
  · simp [revLabel]

theorem revLabel_sign {e : Label d N} (h : phaseMove e.1.val e.2 ∈ cube d N)
    (x : Spin (Vertex d N)) :
    spinSign (x (p0 (revLabel e h))) * spinSign (x (q0 (revLabel e h))) =
      spinSign (x (p0 e)) * spinSign (x (q0 e)) := by
  have hv : phaseMove (revLabel e h).1.val (revLabel e h).2 ∈ cube d N :=
    (revLabel_value h).symm ▸ e.1.property
  have hq : q0 (revLabel e h) = p0 e := by
    rw [q0,dite_eq_left hv]
    exact congrArg some (Subtype.ext (revLabel_value h))
  rw [hq,q0,dite_eq_left h,mul_comm]
  rfl

end Susc.Free.SL
end
end IsingStability.Stopped
