import Dual28Geom

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A B : Finset Bond} {n : ℕ} {c v : Cell} {d : Dir}

def hit (A : Finset Bond) (e : Bond) : Bool := decide (e ∈ A)

def parity (A : Finset Bond) (v : Cell) :=
  (hit A (arc v (true,false)) ^^ hit A (arc v (true,true))) ^^
  (hit A (arc v (false,false)) ^^ hit A (arc v (false,true)))

def Closed (A : Finset Bond) := ∀ v, parity A v = false

theorem hit_sdiff (hs : B ⊆ A) (e : Bond) :
    hit (A \ B) e = (hit A e ^^ hit B e) := by
  by_cases he : e ∈ B
  · simp [hit,he,hs he]
  simp [hit,he]

theorem xor_collect : ∀ (a b c d e f g h : Bool),
    (((a ^^ b) ^^ (c ^^ d)) ^^ ((e ^^ f) ^^ (g ^^ h))) =
    (((a ^^ c) ^^ (e ^^ g)) ^^ ((b ^^ d) ^^ (f ^^ h))) := by
  decide

theorem parity_sdiff (hs : B ⊆ A) (v : Cell) :
    parity (A \ B) v = (parity A v ^^ parity B v) := by
  simp only [parity,hit_sdiff hs]
  exact xor_collect _ _ _ _ _ _ _ _

theorem single_arc (v c : Cell) (d : Dir) :
    parity {arc c d} v = (decide (v = c) ^^ decide (v = next c d)) := by
  have hn := next_ne c d
  by_cases hv : v = c
  · subst v
    obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> simp [parity,hit,arc_eq,hn.symm,rev]
  by_cases he : v = next c d
  · obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> simp [parity,hit,arc_eq,he,hn,rev]
  simp [parity,hit,arc_eq,hv,he]

theorem parity_witness (h : parity A v = true) : ∃ d, arc v d ∈ A := by
  by_contra! hn
  simp [parity,hit,hn] at h

end
end IsingStability.Stopped.Susc.Free.Pei
