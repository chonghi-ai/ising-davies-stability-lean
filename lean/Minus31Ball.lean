import Minus31Flip

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {d R t : ℕ}

def ball (d R t : ℕ) : Finset (Vertex d R) := Finset.univ.filter (SL.inside t)

def block (A : Finset (Label d R)) (t : ℕ) := inside p0 q0 none (ball d R t) A

theorem at_ball (v : Vertex d R) : v ∈ ball d R t ↔ SL.inside t v := by simp [ball]

theorem at_block (A : Finset (Label d R)) (v : Vertex d R) :
    v ∈ block A t ↔ SL.inside t v ∧ FK.Con p0 q0 A none v := by
  rw [block,inside,Finset.mem_filter,at_ball]

theorem exclude (A : Finset (Label d R)) (t : ℕ) : none ∉ block A t :=
  fun h => ((at_block _ _).mp h).1

theorem smaller (A : Finset (Label d R)) {s : ℕ} (ht : s ≤ t) : block A s ⊆ block A t := by
  rintro (_ | v) h
  · exact (exclude A _ h).elim
  rw [at_block] at h ⊢
  exact ⟨cube_sub d ht h.1,h.2⟩

theorem next {A : Finset (Label d R)} {e : Label d R} (he : e ∈ A) (ht : t < R) :
    (p0 e ∈ block A t → q0 e ∈ block A (t+1)) ∧
    (q0 e ∈ block A t → p0 e ∈ block A (t+1)) := by
  simp only [at_block,in_target ht.le,in_target (show t+1 ≤ R from ht)]
  refine ⟨fun h => ⟨move_cube h.1 _,fun x hx => (h.2 x hx).trans (hx e he)⟩,fun h => ⟨?_,fun x hx => (h.2 x hx).trans (hx e he).symm⟩⟩
  have hv := move_cube h.1 (e.2.1,!e.2.2)
  rw [show phaseMove (phaseMove e.1.val e.2) (e.2.1,!e.2.2) = e.1.val from undo_step _ _ _] at hv
  exact hv

theorem grow {A : Finset (Label d R)} (ht : t < R) (hp : (block A t).Nonempty) :
    (block A t).card < (block A (t+1)).card := by
  by_contra! h
  have he := Finset.eq_of_subset_of_card_le (smaller A (Nat.le_succ t)) h
  obtain ⟨v,hv⟩ := hp
  let x : Spin (Vertex d R) := fun i => decide (i ∈ block A t)
  have hx : FK.Sat p0 q0 A x := by
    intro e he'
    have hu := next he' ht
    rw [← he] at hu
    simp only [x,show p0 e ∈ block A t ↔ q0 e ∈ block A t from ⟨hu.1,hu.2⟩]
  have hz := ((at_block _ _).mp hv).2 x hx
  simp [x,exclude,hv] at hz

theorem reach {A : Finset (Label d R)} {s : ℕ} (hs : (block A s).Nonempty)
    (ht : s+t ≤ R) : t ≤ (block A (s+t)).card := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [← Nat.add_assoc] at ht ⊢
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
      (grow ht (hs.mono (smaller A (Nat.le_add_right _ _)))))

end
end IsingStability.Stopped.Susc.Free.SL.Minus
