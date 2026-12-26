import SwitchCount
import SwitchFlow
import TorusDefect

/-!
# The source of the switching error

The factor two for the final single-site oscillation cancels the half
in the local map bound. All discarded maps are evaluated on the same
observable, allowing an exact interchange of the three finite sums.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))

include he hK in
theorem switch_one_source [DecidableEq A] (s : Finset A) (Y : Block (Spin (TorusSite d L))) :
    2 * ‖observableDual (familyGen J h β κ ε P K Finset.univ) Y -
      observableDual (familyGen J h β κ ε P K s) Y‖ ≤
      ε * ∑ a ∈ Finset.univ \ s,
        perturbWeight P K a * ∑ l ∈ Finset.univ.filter (P a), fullQ l Y := by
  simp only [familyGen, dual_add, dual_smul, LinearMap.add_apply, LinearMap.smul_apply,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he,
    dual_sum, sum_at]
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ s), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ he
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (mul_le_mul_of_nonneg_left (perturb_local_bound (P a) (K a) (hK a) Y)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold perturbWeight
  exact le_of_eq (by ring)

include he hK in
theorem switch_source_load (Y : Block (Spin (TorusSite d L))) :
    switchSource (familyGen J h β κ ε P K Finset.univ)
        (fun j => familyGen J h β κ ε P K (outsideTerms j R P)) Y ≤
      ε * ∑ l, switchLoad R P (perturbWeight P K) l * fullQ l Y := by
  classical
  rw [← switch_count, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    switch_one_source J h β κ ε P K he hK (outsideTerms j R P) Y

include he hK in
theorem switch_source_uniform (C : ℝ) (hc : ∀ l, switchLoad R P (perturbWeight P K) l ≤ C)
    (Y : Block (Spin (TorusSite d L))) :
    switchSource (familyGen J h β κ ε P K Finset.univ)
        (fun j => familyGen J h β κ ε P K (outsideTerms j R P)) Y ≤
      ε * C * totalQ Y := by
  refine (switch_source_load R J h β κ ε P K he hK Y).trans ?_
  rw [mul_assoc, totalQ, Finset.mul_sum _ _ C]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (hc l) (fullQ_nonneg l Y)) he

end
end IsingStability.Stopped
