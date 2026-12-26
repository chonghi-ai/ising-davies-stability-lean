import Free26Shell

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
abbrev Bond := PhaseSite 2 × Fin 2
def tip (e : Bond) : PhaseSite 2 := phaseMove e.1 (e.2,true)

abbrev Cell := ℤ × ℤ
abbrev Dir := Bool × Bool
def pt (i j : ℤ) : PhaseSite 2 := fun k => if k = 0 then i else j

def arc (c : Cell) (d : Dir) : Bond :=
  if d.1 then (pt c.1 (if d.2 then c.2 + 1 else c.2),0)
  else (pt (if d.2 then c.1 + 1 else c.1) c.2,1)

def next (c : Cell) (d : Dir) : Cell :=
  if d.1 then (c.1,if d.2 then c.2 + 1 else c.2 - 1)
  else (if d.2 then c.1 + 1 else c.1 - 1,c.2)

def draw : Cell → List Dir → Finset Bond
  | _, [] => ∅
  | c, d :: w => insert (arc c d) (draw (next c d) w)

def encode (k : ℕ) (a : Fin k × (Fin k → Dir)) :=
  draw (a.1.val,0) (List.ofFn a.2)

def Valid (n : ℕ) (A : Finset Bond) :=
  ∃ y : PhaseSite 2 → Bool, (∀ z, z ∉ cube 2 n → y z = true) ∧
    ∀ e : Bond, (y e.1 ≠ y (tip e) ↔ e ∈ A)

open Classical
def Candidates (n k : ℕ) : Finset (Finset Bond) :=
  (Finset.univ.image (encode k)).filter fun A => A.card = k ∧ Valid n A

theorem candidates_spec {n k : ℕ} {A : Finset Bond} (h : A ∈ Candidates n k) :
    A.card = k ∧ ∃ y : PhaseSite 2 → Bool, (∀ z, z ∉ cube 2 n → y z = true) ∧
      ∀ e : Bond, (y e.1 ≠ y (tip e) ↔ e ∈ A) := (Finset.mem_filter.mp h).2

theorem candidates_card (n k : ℕ) : (Candidates n k).card ≤ k * 4^k := by
  unfold Candidates
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  simp [Dir,Fintype.card_prod]

end
end IsingStability.Stopped.Susc.Free.Pei
