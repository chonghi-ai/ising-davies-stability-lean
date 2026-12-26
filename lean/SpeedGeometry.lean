import SpeedDefs

/-!
# Target graph geometry for finite speed

Use the ambient torus distance even when the set of possible intermediate
sites is restricted to the ball. A walk on that ball still has at most 2d
choices of next vertex.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {d L : ℕ}

theorem torusDepth_comm (x y : TorusSite d L) :
    torusDepth x y = torusDepth y x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDist,coordDist,coordGap_comm]

theorem torusDepth_le_walk_from (j x : TorusSite d L) {z : TorusSite d L} {n : ℕ}
    (hw : TorusWalk x z n) : torusDepth j z ≤ torusDepth j x + n := by
  induction hw with
  | nil => exact le_rfl
  | step _ he ih => exact (torusDepth_step j _ _ he).trans (Nat.succ_le_succ ih)

theorem torusDepth_triangle (hL : 3 ≤ L) (j x z : TorusSite d L) :
    torusDepth j z ≤ torusDepth j x + torusDepth x z :=
  torusDepth_le_walk_from j x (torusDepth_walk hL x z)

/-- Restrict the ambient neighbour list to the ball without changing distances. -/
def torusSpeedGeometry (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ) :
    SpeedGeometry (torusShell d L hL j R) (2*d) := by
  let p := fun x : CoreAt (torusDepth j) R ⊕ LayersAt (torusDepth j) R =>
    depthChart (torusDepth j) R (.inl x)
  refine {
    dist := fun x z => torusDepth (p x) (p z)
    near := fun x => Finset.univ.filter (fun y => p y ∈ torusNbr (p x))
    zero := fun _ => torusDepth_self _
    degree := ?_
    hop := ?_
    step := ?_ }
  · intro x
    refine le_trans ?_ (torusNbr_card hL (p x)).le
    apply Finset.card_le_card_of_injOn p
    · exact fun _ hy => (Finset.mem_filter.mp hy).2
    · exact fun _ _ _ _ he => Sum.inl.inj ((depthChart (torusDepth j) R).injective he)
  · intro i y hy
    have he : p y ∈ torusNbr (p i.val) :=
      (chartNbr_iff (torusDepth j) R torusNbr (.inl i.val) (.inl y)).mp hy
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (torusNbr_symm _ _).mp he⟩⟩
  · intro x y z hy
    rw [torusDepth_comm (p x),torusDepth_comm (p y)]
    exact torusDepth_step _ _ _ ((torusNbr_symm _ _).mp (Finset.mem_filter.mp hy).2)

/-- The shared layers start at ambient distance R-1 from the centre. -/
theorem torusSpeedGeometry_layer (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (x : CoreAt (torusDepth j) R ⊕ LayersAt (torusDepth j) R)
    (s : LayersAt (torusDepth j) R) :
    R ≤ torusDepth j (depthChart (torusDepth j) R (.inl x)) +
      (torusSpeedGeometry hL j R).dist x (.inr s) + 1 :=
  s.property.1.trans (Nat.succ_le_succ
    (torusDepth_triangle hL j (depthChart (torusDepth j) R (.inl x)) s.val))

end
end IsingStability.Stopped
