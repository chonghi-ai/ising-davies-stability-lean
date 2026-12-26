import Lemma32
import PropagationMatrix

/-!
# Adding local commutator bounds

Each support contributes a row of the comparison matrix. Summing over a
subfamily and then paying for the whole list gives a common majorant
independent of which perturbations were discarded.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def defectCost (D : EndBlock (Spin V)) (k : V) (O : Block (Spin V)) :=
  ‖spinDefect (observableDual D) k false O‖ + ‖spinDefect (observableDual D) k true O‖

theorem defectCost_nonneg (D : EndBlock (Spin V)) (k : V) (O : Block (Spin V)) :
    0 ≤ defectCost D k O := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem defectCost_add (D E : EndBlock (Spin V)) (k : V) (O : Block (Spin V)) :
    defectCost (D + E) k O ≤ defectCost D k O + defectCost E k O := by
  have he (z : Bool) : spinDefect (observableDual (D + E)) k z O =
      spinDefect (observableDual D) k z O + spinDefect (observableDual E) k z O := by
    simp only [spinDefect, dual_add, LinearMap.add_apply, map_add, add_sub_add_comm]
  unfold defectCost
  rw [he, he, add_add_add_comm (‖spinDefect (observableDual D) k false O‖)]
  exact add_le_add (norm_add_le _ _) (norm_add_le _ _)

theorem defectCost_scale (D : EndBlock (Spin V)) (ε : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (k : V) (O : Block (Spin V)) : defectCost (ε • D) k O ≤ defectCost D k O := by
  unfold defectCost spinDefect
  simp only [dual_smul, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg he]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) he1)
    (mul_le_of_le_one_left (norm_nonneg _) he1)

variable {A : Type}

theorem defectCost_sum (s : Finset A) (D : A → EndBlock (Spin V)) (k : V)
    (O : Block (Spin V)) :
    defectCost (∑ a ∈ s, D a) k O ≤ ∑ a ∈ s, defectCost (D a) k O := by
  have he (z : Bool) : spinDefect (observableDual (∑ a ∈ s, D a)) k z O =
      ∑ a ∈ s, spinDefect (observableDual (D a)) k z O := by
    simp only [spinDefect, dual_sum, sum_at, map_sum, Finset.sum_sub_distrib]
  unfold defectCost
  rw [he, he, Finset.sum_add_distrib]
  exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

theorem defectCost_subfamily [Fintype A] (P : A → V → Prop)
    [∀ a, DecidablePred (P a)] (w : A → ℝ) (D : A → EndBlock (Spin V))
    (s : Finset A) (k : V) (O : Block (Spin V))
    (h : ∀ a, defectCost (D a) k O ≤
      2 * ∑ l, (if P a k ∧ P a l then w a else 0) * fullQ l O) :
    defectCost (∑ a ∈ s, D a) k O ≤ ∑ l, 2 * pairLoad P w k l * fullQ l O := by
  refine (defectCost_sum s D k O).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun a _ _ => defectCost_nonneg (D a) k O)).trans ?_
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [pairLoad, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  exact le_of_eq (congrArg (fun x : ℝ => 2*x) (Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => by
      by_cases ha : P a k ∧ P a l <;> simp only [ha, ↓reduceIte]))

theorem perturb_family_bound [Fintype A] (P : A → V → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hK : ∀ a, IsGKLS (K a)) (ε : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (s : Finset A) (k : V) (O : Block (Spin V)) :
    defectCost (ε • ∑ a ∈ s, onSupport (P a) (K a)) k O ≤
      ∑ l, 2 * pairLoad P (perturbWeight P K) k l * fullQ l O := by
  refine (defectCost_scale _ ε he he1 k O).trans
    (defectCost_subfamily P _ (fun a => onSupport (P a) (K a)) s k O ?_)
  intro a
  rw [two_mul]
  exact add_le_add (perturb_defect_bound (P a) (K a) (hK a) k false O)
    (perturb_defect_bound (P a) (K a) (hK a) k true O)

end
end IsingStability.Stopped
