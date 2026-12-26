import Sharp29Defs
import Rows29Defs
import Ghost27Free

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL

variable {d N : ℕ}

/-- Discard the option wrapper and retain the selected lattice vertices. -/
def ghostShape (S : Finset (Vertex d N)) : Finset (PhaseSite d) :=
  (Finset.univ.filter (fun j : ↥(cube d N) => some j ∈ S)).image Subtype.val

theorem ghostShape_sub (S : Finset (Vertex d N)) : ghostShape S ⊆ cube d N := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact i.property

theorem ghostShape_mem (S : Finset (Vertex d N)) (i : ↥(cube d N)) :
    i.val ∈ ghostShape S ↔ some i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact Subtype.ext he ▸ (Finset.mem_filter.mp hj).2
  intro h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem ghostShape_tip {S : Finset (Vertex d N)} (hn : none ∉ S) (e : Label d N) :
    phaseMove e.1.val e.2 ∈ ghostShape S ↔ q0 e ∈ S := by
  by_cases he : phaseMove e.1.val e.2 ∈ cube d N
  · rw [q0,dite_eq_left he]
    exact ghostShape_mem S ⟨_,he⟩
  rw [q0,dite_eq_right he]
  exact iff_of_false (fun h => he (ghostShape_sub S h)) hn

def shapeDirs (S : Finset (Vertex d N)) : Finset (Label d N) :=
  Finset.univ.filter fun e => e.1.val ∈ ghostShape S ∧ phaseMove e.1.val e.2 ∈ ghostShape S

theorem shapeDirs_mem (S : Finset (Vertex d N)) (e : Label d N) :
    e ∈ shapeDirs S ↔ e.1.val ∈ ghostShape S ∧ phaseMove e.1.val e.2 ∈ ghostShape S :=
  by simp [shapeDirs]

theorem shape_inner {S : Finset (Vertex d N)} (hn : none ∉ S) :
    FK.inner p0 q0 (H d N) S = (shapeDirs S).filter (fun e => e.2.2 = true) := by
  ext e
  rw [FK.inner,Finset.mem_filter,H_mem,Finset.mem_filter,shapeDirs_mem,ghostShape_mem,
    ghostShape_tip hn,p0]
  constructor
  · rintro ⟨ha,hu,hv⟩
    have hm := ghostShape_sub S ((ghostShape_tip hn e).mpr hv)
    exact ⟨⟨hu,hv⟩,ha.resolve_right (not_not.mpr hm)⟩
  · exact fun ⟨hu,ha⟩ => ⟨Or.inl ha,hu⟩

theorem shape_half {S : Finset (Vertex d N)} (hn : none ∉ S) (K : ℝ) (x : Spin (Vertex d N)) :
    logWt p0 q0 K (FK.inner p0 q0 (H d N) S) x = logWt p0 q0 (K/2) (shapeDirs S) x := by
  let D := shapeDirs S
  let a (e : Label d N) := e.2.2 = true
  let f (e : Label d N) := K/2 * (spinSign (x (p0 e)) * spinSign (x (q0 e)))
  have hD (e : Label d N) (he : e ∈ D) : phaseMove e.1.val e.2 ∈ cube d N :=
    ghostShape_sub S ((shapeDirs_mem S e).mp he).2
  have hR (e : Label d N) (he : e ∈ D) : revLabel e (hD e he) ∈ D := by
    apply (shapeDirs_mem S _).mpr
    rw [revLabel_value]
    exact ⟨((shapeDirs_mem S e).mp he).2,((shapeDirs_mem S e).mp he).1⟩
  have hs : (∑ e ∈ D.filter a, f e) = ∑ e ∈ D.filter (fun e => ¬a e), f e := by
    refine Finset.sum_bij' (fun e he => revLabel e (hD e (Finset.mem_filter.mp he).1))
      (fun e he => revLabel e (hD e (Finset.mem_filter.mp he).1)) ?_ ?_
      (fun _ _ => revLabel_invol _ _) (fun _ _ => revLabel_invol _ _) ?_
    · intro e he
      obtain ⟨hd,ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hR e hd,by simp only [a,revLabel]; simp [show e.2.2 = true from ha]⟩
    · intro e he
      obtain ⟨hd,ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hR e hd,by simpa [a,revLabel] using ha⟩
    · intro e he
      exact congrArg (K/2 * ·) (revLabel_sign _ x).symm
  rw [shape_inner hn,logWt,logWt,← Finset.sum_filter_add_sum_filter_not D a f,← hs,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold f
  ring

end Susc.Free.SL

end
end IsingStability.Stopped
