import BallCounting

/-!
# Diameter bounds on the periodic graph

Use nearest-neighbour walk length for the diameter of a support.
The enclosing box bound applies to real radii, including radii
smaller than one and radii reaching across the periodic seam.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {d L : ℕ}

theorem torus_depth_le_diameter (x y : TorusSite d L) :
    torusDepth x y ≤ d * (L/2) := by
  calc
    torusDepth x y ≤ ∑ _i : Fin d, L/2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold coordDist
      omega
    _ = d * (L/2) := by simp

theorem geoBall_all_of_diameter (x : TorusSite d L) {R : ℕ}
    (hR : d * (L/2) ≤ R) : geoBall x R = Finset.univ := by
  exact Finset.eq_univ_of_forall fun y =>
    (mem_geoBall x y R).mpr ((torus_depth_le_diameter x y).trans hR)

variable {A : Type} (P : A → TorusSite d L → Prop)

def RangeBound (r : ℝ) : Prop :=
  ∀ a x y, P a x → P a y → (torusDepth x y : ℝ) ≤ r

theorem range_bound_iff_walk (hL : 3 ≤ L) (r : ℝ) :
    RangeBound P r ↔
      ∀ a x y, P a x → P a y → ∃ n : ℕ, TorusWalk x y n ∧ (n : ℝ) ≤ r := by
  constructor
  · intro h a x y hx hy
    exact ⟨_, torusDepth_walk hL x y, h a x y hx hy⟩
  · intro h a x y hx hy
    obtain ⟨_, hw, hr⟩ := h a x y hx hy
    exact (Nat.cast_le.mpr (torusDepth_le_walk hw)).trans hr

theorem range_support_subset (r : ℝ) (h : RangeBound P r)
    (a : A) (x : TorusSite d L) (hx : P a x) :
    Finset.univ.filter (P a) ⊆ geoBall x ⌊r⌋₊ := by
  intro y hy
  exact (mem_geoBall _ _ _).mpr (Nat.le_floor (h a x y hx (Finset.mem_filter.mp hy).2))

theorem range_card_floor (r : ℝ) (h : RangeBound P r) (a : A) :
    (Finset.univ.filter (P a)).card ≤ (2*⌊r⌋₊+1)^d := by
  by_cases hn : (Finset.univ.filter (P a)).Nonempty
  · obtain ⟨x,hx⟩ := hn
    exact (Finset.card_le_card (range_support_subset P r h a x (Finset.mem_filter.mp hx).2)).trans
      (geoBall_card_le _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

theorem range_card_le (r : ℝ) (hr : 0 ≤ r) (h : RangeBound P r) (a : A) :
    ((Finset.univ.filter (P a)).card : ℝ) ≤ (2*r+1)^d := by
  have hf := Nat.floor_le hr
  have hcast : ((Finset.univ.filter (P a)).card : ℝ) ≤ (2*(⌊r⌋₊ : ℝ)+1)^d := by
    exact_mod_cast range_card_floor P r h a
  exact hcast.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hf]) _)

end
end IsingStability.Stopped
