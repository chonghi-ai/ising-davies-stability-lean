import Ghost29Exits
import Sharp29Disintegrate

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (p q : L → V) (b : V) (E : Finset L)

abbrev State (V L : Type) := Spin V × Finset L

def admissible : Finset (State V L) :=
  (Finset.univ ×ˢ E.powerset).filter fun z => z.1 b = false ∧ FK.Sat p q z.2 z.1

omit [DecidableEq L] in
theorem allowed (z : State V L) :
    z ∈ admissible p q b E ↔ z.2 ⊆ E ∧ z.1 b = false ∧ FK.Sat p q z.2 z.1 := by
  simp [admissible]

def weight (u h : ℝ) (z : State V L) :=
  u ^ z.2.card * Real.exp (h * ∑ i, spinSign (z.1 i))

omit [DecidableEq V] [DecidableEq L] in
theorem weight_nn {u : ℝ} (hu : 0 ≤ u) (h : ℝ) (z : State V L) :
    0 ≤ weight u h z := by unfold weight; positivity

def inside (S : Finset V) (A : Finset L) :=
  S.filter fun v => FK.Con p q A b v

def cut (S : Finset V) (A : Finset L) :=
  A.filter fun e => ¬ (p e ∈ S ↔ q e ∈ S)

def flip (S : Finset V) (x : Spin V) : Spin V := fun i => if i ∈ S then !(x i) else x i

def swap (S : Finset V) (z : State V L) : State V L := (flip S z.1,z.2 \ cut p q S z.2)

theorem closed {S : Finset V} {z : State V L} (hz : z ∈ admissible p q b E) (hb : b ∉ S) :
    swap p q S z ∈ admissible p q b E := by
  obtain ⟨ha,hx,hs⟩ := (allowed _ _ _ _ _).mp hz
  refine (allowed _ _ _ _ _).mpr ⟨Finset.Subset.trans Finset.sdiff_subset ha,by simp [swap,flip,hb,hx],?_⟩
  intro e he
  obtain ⟨he',hn⟩ := Finset.mem_sdiff.mp he
  have h : p e ∈ S ↔ q e ∈ S := by
    by_contra ho
    exact hn (Finset.mem_filter.mpr ⟨he',ho⟩)
  simp only [swap,flip,h,hs e he']

def restore (U : Finset V) (y : State V L) (B : Finset L) : State V L :=
  (flip (inside p q b U (y.2 ∪ B)) y.1,y.2 ∪ B)

omit [Fintype V] in
theorem decode (U : Finset V) (z : State V L) :
    let S := inside p q b U z.2
    restore p q b U (swap p q S z) (cut p q S z.2) = z := by
  dsimp only [restore,swap]
  have hs : cut p q (inside p q b U z.2) z.2 ⊆ z.2 := Finset.filter_subset _ _
  rw [Finset.sdiff_union_of_subset hs]
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [flip]
  split <;> simp

end
end IsingStability.Stopped.Susc.Free.SL.Minus

