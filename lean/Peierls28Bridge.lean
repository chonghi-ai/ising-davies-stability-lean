import Ghost27Site
import Dual28Defs

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {n k : ℕ} {A : Finset Bond}

def readSpin (x : Spin (SL.Vertex 2 n)) (z : PhaseSite 2) :=
  if h : z ∈ cube 2 n then x (some ⟨z,h⟩) else x none

def relSpin (x : Spin (SL.Vertex 2 n)) (z : PhaseSite 2) :=
  if x none then readSpin x z else !(readSpin x z)

theorem read_some (x : Spin (SL.Vertex 2 n)) (i : ↥(cube 2 n)) :
    readSpin x i.val = x (some i) := by simp [readSpin,i.property]

theorem read_other (x : Spin (SL.Vertex 2 n)) (e : SL.Label 2 n) :
    readSpin x (phaseMove e.1.val e.2) = x (q0 e) := by
  unfold readSpin q0
  split <;> rfl

theorem rel_plus (x : Spin (SL.Vertex 2 n)) (z) (hz : z ∉ cube 2 n) :
    relSpin x z = true := by cases h : x none <;> simp [relSpin,readSpin,h,hz]

theorem rel_minus (x : Spin (SL.Vertex 2 n)) (i : ↥(cube 2 n)) (hi : i.val = 0)
    (hx : x (some i) ≠ x none) : relSpin x 0 = false := by
  rw [← hi,relSpin,read_some]
  cases h : x none <;> cases g : x (some i) <;> simp_all

def primal (e : SL.Label 2 n) : Bond :=
  (if e.2.2 then e.1.val else phaseMove e.1.val e.2, e.2.1)

theorem primal_ne (x : Spin (SL.Vertex 2 n)) (e : SL.Label 2 n) :
    (readSpin x (primal e).1 ≠ readSpin x (tip (primal e))) ↔ x (p0 e) ≠ x (q0 e) := by
  rw [← read_other x e, p0, ← read_some x e.1]
  rcases e with ⟨i,j,b⟩
  cases b
  · change (readSpin x (phaseMove i.val (j,false)) ≠
      readSpin x (phaseMove (phaseMove i.val (j,false)) (j,!false))) ↔ _
    rw [undo_step]
    exact ne_comm
  · rfl

theorem rel_ne (x : Spin (SL.Vertex 2 n)) (e : SL.Label 2 n) :
    (relSpin x (primal e).1 ≠ relSpin x (tip (primal e))) ↔ x (p0 e) ≠ x (q0 e) := by
  rw [← primal_ne]
  cases h : x none <;> simp [relSpin,h]

def mask (n : ℕ) (y : PhaseSite 2 → Bool) : Spin (SL.Vertex 2 n)
  | none => true
  | some i => y i.val

theorem read_mask {y : PhaseSite 2 → Bool} (hy : ∀ z, z ∉ cube 2 n → y z = true) :
    readSpin (mask n y) = y := by
  funext z
  rw [readSpin]
  split
  · rfl
  · rename_i h
    exact (hy z h).symm

def crossed (n : ℕ) (A : Finset Bond) : Finset (SL.Label 2 n) :=
  (H 2 n).filter fun l => primal l ∈ A

theorem crossed_card (h : Valid n A) : A.card ≤ (crossed n A).card := by
  obtain ⟨y,hy,hs⟩ := h
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := crossed n A) (f := primal))
  intro e he
  suffices ∃ l ∈ H 2 n, primal l = e by
    obtain ⟨l,hl,heq⟩ := this
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,heq.symm ▸ he⟩,heq⟩
  by_cases ha : e.1 ∈ cube 2 n
  · exact ⟨(⟨e.1,ha⟩,e.2,true), (H_mem _).mpr (.inl rfl),rfl⟩
  have hb : tip e ∈ cube 2 n := by
    by_contra ht
    exact (hs e).mpr he ((hy _ ha).trans (hy _ ht).symm)
  have hu : phaseMove (tip e) (e.2,false) = e.1 := undo_step e.1 e.2 true
  refine ⟨(⟨tip e,hb⟩,e.2,false), (H_mem _).mpr (.inr ?_),?_⟩
  · change phaseMove (tip e) (e.2,false) ∉ cube 2 n
    rwa [hu]
  · exact Prod.ext hu rfl

theorem length_le (h : A ∈ Candidates n k) : k ≤ (H 2 n).card := by
  obtain ⟨hk,hs⟩ := candidates_spec h
  rw [← hk]
  exact (crossed_card hs).trans (Finset.card_le_card (Finset.filter_subset _ _))

end Susc.Free.Pei
end
end IsingStability.Stopped
