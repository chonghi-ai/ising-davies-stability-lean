import TraceNormJordan
import SwitchSource
import ScalarBarrier
import ComparisonChart

/-!
# Fixed-volume perturbations

Compare the perturbed flow with the unperturbed flow by a single
switch and a linear barrier. Contractivity of the observable flow
keeps the source constant. Duality then controls the trace norm for
arbitrary inputs. Empty supports have zero weight by the local bound.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

section General
variable {U : Type} [Fintype U] [DecidableEq U]

theorem traceNorm_test_opNorm (Y A : Block U) :
    ‖matrixTrace U (Y * A)‖ ≤ ‖A‖ * traceNorm Y := by
  by_cases h : A = 0
  · simp [h]
  have ha := norm_pos_iff.mpr h
  have hb := traceNorm_test Y (‖A‖⁻¹ • A) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne'])
  rw [Matrix.mul_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at hb
  exact (inv_mul_le_iff₀ ha).mp hb

theorem switch_linear_bound (D B : EndBlock U) (hD : IsGKLS D) (hB : IsGKLS B)
    (C : ℝ) (hb : ∀ A, ‖A‖ ≤ 1 → ‖observableDual D A - observableDual B A‖ ≤ C)
    (T : ℝ) (hT : 0 ≤ T) (A : Block U) (ha : ‖A‖ ≤ 1) :
    ‖EntryFlow.flow (observableDual D) T A - EntryFlow.flow (observableDual B) T A‖ ≤ C*T := by
  let E : Unit → EndBlock U := fun _ => B
  have hh : switchCost D E A T ≤ (2*C)*T := by
    refine backward_barrier T hT _ (fun t => (2*C)*t) (fun _ => 2*C)
      (switchCost_continuous D E A) ?_ ?_ ?_
    · intro t
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2*C)
    · simp [switchCost_zero]
    intro t ht _ ε he
    have hs : switchSource D E (EntryFlow.flow (observableDual D) t A) ≤ 2*C := by
      simp only [switchSource, E, Fintype.sum_unique]
      exact mul_le_mul_of_nonneg_left (hb _ ((flow_contraction D hD t ht.le A).trans ha))
        (by norm_num)
    filter_upwards [switch_increment D E (fun _ => hB) A t ε he, eventually_mem_nhdsWithin]
      with s h hs'
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl)
      (le_of_lt (show 0 < s from hs')))
  simp only [switchCost, E, Fintype.sum_unique, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp hh

theorem switch_traceNorm_bound (D B : EndBlock U) (hD : IsGKLS D) (hB : IsGKLS B)
    (C : ℝ) (hb : ∀ A, ‖A‖ ≤ 1 → ‖observableDual D A - observableDual B A‖ ≤ C)
    (T : ℝ) (hT : 0 ≤ T) (Y : Block U) :
    traceNorm (EntryFlow.flow D T Y - EntryFlow.flow B T Y) ≤ C*T*traceNorm Y := by
  apply traceNorm_le
  intro A ha
  rw [Matrix.sub_mul, map_sub, trace_flow_dual_real D hD, trace_flow_dual_real B hB,
    ← map_sub, ← Matrix.mul_sub, flowDual_eq_exp D hD, flowDual_eq_exp B hB]
  exact (traceNorm_test_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (switch_linear_bound D B hD hB C hb T hT A ha) (traceNorm_nonneg Y))

end General

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
  [∀ a, DecidablePred (P a)] (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
  (H : ℝ) (hload : WeightBound P (perturbWeight P K) H)

include hK hload in
theorem perturbWeight_sum : ∑ a, perturbWeight P K a ≤ ((L^d : ℕ) : ℝ) * H := by
  have hb (i : TorusSite d L) : pairLoad P (perturbWeight P K) i i ≤ H := by
    refine le_trans ?_ (hload i)
    rw [← pairLoad_column]
    exact Finset.single_le_sum (fun j _ => pairLoad_nonneg _ _ (perturbWeight_nonneg P K) j i)
      (Finset.mem_univ i)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  unfold pairLoad at ht
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, torusSite_card, nsmul_eq_mul] at ht
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) ht
  by_cases ha : ∃ i, P a i
  · obtain ⟨i, hi⟩ := ha
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) (Finset.mem_univ i))
    · simp [hi]
    · split
      · exact perturbWeight_nonneg _ _ _
      · exact le_rfl
  · have hz : Finset.univ.filter (P a) = ∅ := by
      ext i
      simp [show ¬ P a i from fun h => ha ⟨i,h⟩]
    have hn : perturbWeight P K a ≤ 0 := by
      refine inducedNorm_le _ _ le_rfl fun O => ?_
      simpa only [hz, Finset.sum_empty, mul_zero, zero_mul] using
        perturb_local_bound (P a) (K a) (hK a) O
    refine hn.trans (Finset.sum_nonneg fun _ _ => ?_)
    split
    · exact perturbWeight_nonneg _ _ _
    · exact le_rfl

include he hK hload in
theorem fixed_perturb_source (O : Block (Spin (TorusSite d L))) (ho : ‖O‖ ≤ 1) :
    ‖observableDual (familyGen J h β κ ε P K Finset.univ) O -
      observableDual (familyGen J h β κ ε P K ∅) O‖ ≤ ε * (((L^d : ℕ) : ℝ) * H) := by
  simp only [familyGen, dual_add, dual_smul, LinearMap.add_apply, LinearMap.smul_apply,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he,
    dual_sum, sum_at]
  rw [Finset.sum_empty, sub_zero]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) he
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (perturbWeight_sum P K hK H hload)
  exact (inducedNorm_bound _ _).trans (mul_le_of_le_one_right (inducedNorm_nonneg _) ho)

variable (T : ℝ) (hT : 0 ≤ T)
include hk he hK hload hT

theorem fixed_perturb_norm (ρ : Block (Spin (TorusSite d L))) :
    traceNorm (EntryFlow.flow (familyGen J h β κ ε P K Finset.univ) T ρ -
      EntryFlow.flow (familyGen J h β κ ε P K ∅) T ρ) ≤
        ε * T * ((L^d : ℕ) : ℝ) * H * traceNorm ρ := by
  refine (switch_traceNorm_bound _ _ (familyGen_gkls J h β κ ε P K _ hk he hK)
    (familyGen_gkls J h β κ ε P K _ hk he hK) _
    (fixed_perturb_source J h β κ ε P K he hK H hload) T hT ρ).trans_eq ?_
  ring

theorem fixed_perturb (ρ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) :
    traceNorm (EntryFlow.flow (familyGen J h β κ ε P K Finset.univ) T ρ -
      EntryFlow.flow (familyGen J h β κ ε P K ∅) T ρ) ≤
        ε * T * ((L^d : ℕ) : ℝ) * H := by
  simpa only [traceNorm_state ρ hρ, mul_one] using
    fixed_perturb_norm J h β κ ε P K hk he hK H hload T hT ρ

end
end IsingStability.Stopped
