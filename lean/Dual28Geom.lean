import Dual28Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A B : Finset Bond} {n : ℕ} {c v : Cell} {d : Dir}

theorem pt_eq {i j k l : ℤ} : pt i j = pt k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  exact fun ⟨h,g⟩ => h ▸ g ▸ rfl

theorem pt_repr (z : PhaseSite 2) : pt (z 0) (z 1) = z := by
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem tip_h (i j : ℤ) : tip (pt i j,0) = pt (i+1) j := by
  funext k
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> simp [tip,pt,phaseMove]

theorem tip_v (i j : ℤ) : tip (pt i j,1) = pt i (j+1) := by
  funext k
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> simp [tip,pt,phaseMove]

theorem pt_cube (i j : ℤ) : pt i j ∈ cube 2 n ↔ |i| ≤ n ∧ |j| ≤ n := by
  rw [cube_mem]
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  intro h k
  have g : k = 0 ∨ k = 1 := by omega
  rcases g with rfl | rfl
  · exact h.1
  exact h.2

def rev (d : Dir) : Dir := (d.1,!d.2)

theorem next_ne (c : Cell) (d : Dir) : next c d ≠ c := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> simp [next,Prod.ext_iff]

theorem arc_eq (v c : Cell) (a b : Dir) :
    arc v a = arc c b ↔ (v = c ∧ a = b) ∨ (v = next c b ∧ a = rev b) := by
  obtain ⟨j,h⟩ := a
  obtain ⟨k,t⟩ := b
  cases j <;> cases k <;> cases h <;> cases t <;>
    simp [arc,next,rev,pt_eq,Prod.ext_iff] <;> omega

theorem arc_x (c : Cell) (d : Dir) :
    (arc c d).1 0 = c.1 ∨ (arc c d).1 0 = c.1 + 1 := by
  obtain ⟨j,h⟩ := d
  cases j <;> cases h <;> simp [arc,pt]

theorem next_x (c : Cell) (d : Dir) : c.1 ≤ (next c d).1 + 1 := by
  obtain ⟨j,h⟩ := d
  cases j <;> cases h <;> simp [next]
  omega

end
end IsingStability.Stopped.Susc.Free.Pei
