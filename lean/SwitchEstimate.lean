import SwitchBudget
import SwitchSource
import ScalarBarrier

/-!
# Integrating the switching error by a scalar barrier

A single estimate with arbitrary rate and load suffices for both the
original and the reduced constants.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

theorem switchCost_bound {U I : Type} [Fintype U] [DecidableEq U] [Fintype I]
    (D : EndBlock U) (E : I → EndBlock U) (hE : ∀ j, IsGKLS (E j))
    (O : Block U) (m a q : ℝ) (hm : 0 < m)
    (hb : ∀ t : ℝ, 0 ≤ t →
      switchSource D E (EntryFlow.flow (observableDual D) t O) ≤ a * Real.exp (m*t) * q)
    (T : ℝ) (hT : 0 ≤ T) :
    switchCost D E O T ≤ a * expBudget m T * q := by
  refine backward_barrier T hT (switchCost D E O) (fun t => a * expBudget m t * q)
    (fun t => a * Real.exp (m*t) * q) (switchCost_continuous D E O)
    (fun t => ((expBudget_deriv m hm t).const_mul a).mul_const q) ?_ ?_
  · simp [switchCost_zero, expBudget_zero]
  · intro t ht _ ε hε
    filter_upwards [switch_increment D E hE O t ε hε, eventually_mem_nhdsWithin] with h hh hp
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (hb t ht.le) le_rfl)
      (le_of_lt (show 0 < h from hp)))

variable {d L : ℕ} (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
  (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

include hk he hK hT in
theorem switchCost_torus (m : ℝ) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) t O) ≤
      Real.exp (m*t) * totalQ O)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ l, switchLoad R P (perturbWeight P K) l ≤ C) :
    switchCost (familyGen J h β κ ε P K Finset.univ)
      (fun j => familyGen J h β κ ε P K (outsideTerms j R P)) O T ≤
      ε * C * expBudget m T * totalQ O := by
  refine switchCost_bound _ _
    (fun j => familyGen_gkls J h β κ ε P K (outsideTerms j R P) hk he hK)
    O m (ε*C) (totalQ O) hm ?_ T hT
  intro t ht
  refine (switch_source_uniform R J h β κ ε P K he hK C hc _).trans ?_
  rw [mul_assoc (ε*C)]
  exact mul_le_mul_of_nonneg_left (hp t ht) (mul_nonneg he hC)

end
end IsingStability.Stopped
