import TorusDefect
import CrossSum

/-!
# Perturbative cost for dephasing

The Davies terms have zero Z commutator, and only one Pauli direction
is charged for each perturbation. The resulting coefficient is ε H for
every retained subfamily, including when ε exceeds one.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
  [∀ a, DecidablePred (P a)] (s : Finset A) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))

omit [Fintype A] in
theorem dephasing_defect_eq (i : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    spinDefect (observableDual (familyGen J h β κ ε P K s)) i true O =
      ε • ∑ a ∈ s, spinDefect (observableDual (onSupport (P a) (K a))) i true O := by
  simp only [familyGen, spinDefect, dual_add, dual_smul, dual_sum,
    LinearMap.add_apply, LinearMap.smul_apply, sum_at, map_add, map_smul, map_sum,
    torusSite_Z_comm, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]

include he hK in
theorem dephasing_site_load (i : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    ‖spinDefect (observableDual (familyGen J h β κ ε P K s)) i true O‖ ≤
      ε * ∑ l, pairLoad P (perturbWeight P K) i l * fullQ l O := by
  rw [dephasing_defect_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) he
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => norm_nonneg _)).trans ?_
  refine (Finset.sum_le_sum fun a _ => perturb_defect_bound (P a) (K a) (hK a) i true O).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [pairLoad, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : P a i ∧ P a l <;> simp only [ha, ↓reduceIte, perturbWeight, le_refl]

include he hK in
theorem dephasing_load (H : ℝ) (hb : WeightBound P (perturbWeight P K) H)
    (O : Block (Spin (TorusSite d L))) :
    (∑ i, ‖spinDefect (observableDual (familyGen J h β κ ε P K s)) i true O‖) ≤
      ε * H * totalQ O := by
  refine (Finset.sum_le_sum fun i _ => dephasing_site_load J h β κ ε P K s he hK i O).trans ?_
  rw [← Finset.mul_sum, mul_assoc, Finset.sum_comm, totalQ]
  refine mul_le_mul_of_nonneg_left ?_ he
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_mul, pairLoad_column]
  exact mul_le_mul_of_nonneg_right (hb l) (fullQ_nonneg l O)

end
end IsingStability.Stopped
