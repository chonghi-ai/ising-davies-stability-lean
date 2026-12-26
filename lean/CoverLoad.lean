import CoverContract
import TorusDefect
import CoverScaleCompare

/-! # The two strength budgets with repeated and empty support labels -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


open scoped Classical
variable {d L : ℕ} {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {i // P a i})) [∀ a, DecidablePred (P a)]
    (J h β ε ν : ℝ) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : 0 ≤ ε) (hK : ∀ j, IsGKLS (K j)) (hw : StrengthBound P (perturbWeight P K) ν)

theorem traceSize_scaled {V : Type} [Fintype V] [DecidableEq V] (G : EndBlock V)
    (hg : IsGKLS G) (e : ℝ) (hen : 0 ≤ e) :
    traceSize (e • G) ≤ e * inducedNorm (observableDual G) := by
  have hn := inducedNorm_nonneg (observableDual G)
  apply traceSize_le _ _ (by positivity)
  intro M
  rw [LinearMap.smul_apply,traceNorm_smul,abs_of_nonneg hen,mul_assoc]
  refine mul_le_mul_of_nonneg_left (traceNorm_le _ _ ?_) hen
  intro O ho
  rw [observableDual_trace G hg]
  exact (traceNorm_test_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((inducedNorm_bound _ _).trans (mul_le_of_le_one_right hn ho)) (traceNorm_nonneg M))

include he hK hw in
theorem cover_extra (i : TorusSite d L) :
    (∑ j, if P j i then traceSize (ε • onSupport (P j) (K j)) else 0) ≤ ε * ν := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw i) he)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : P j i
  · simpa only [ite_eq_left h,perturbWeight] using
      traceSize_scaled _ (onSupport_gkls (P j) (hK j)) ε he
  simp [h]

include hl in
theorem cover_incidence (i : TorusSite d L) :
    (Finset.univ.filter fun j => i ∈ closedNbr j).card = 2*d+1 := by
  have he : (Finset.univ.filter fun j => i ∈ closedNbr j) = closedNbr i := by
    ext j
    simp [closedNbr_symm i j]
  rw [he,closedNbr_card hl]

include hl in
theorem cover_strength (i : TorusSite d L) :
    (∑ j, if i ∈ closedNbr j then traceSize (torusSiteGen J h β 0 j) else 0)
       ≤ (↑(2*d+1) : ℝ)*2 := by
  rw [← Finset.sum_filter,← cover_incidence hl i,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  refine (traceSize_gkls _ (torusSiteGen_gkls J h β 0 le_rfl j)).trans ?_
  simpa using torusSite_inducedNorm J h β 0 le_rfl j

include hl hJ hb in
theorem cover_change (i : TorusSite d L) :
    (∑ j, if i ∈ closedNbr j then
       traceSize (torusSiteGen J h β 0 j - torusSiteGen J h 0 0 j) else 0) =
       (↑(2*d+1) : ℝ)*bathSize d J h β := by
  rw [← Finset.sum_filter,← cover_incidence hl i,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun j _ => (appendix_A1 J h β j hl hJ hb 0).1

include hl hJ hb he hK hw in
theorem cover_total_change (i : TorusSite d L) :
    (∑ j, if i ∈ closedNbr j then
       traceSize (torusSiteGen J h β 0 j - torusSiteGen J h 0 0 j) else 0) +
    (∑ j, if P j i then traceSize (ε • onSupport (P j) (K j)) else 0)
      ≤ coverBudget d J h β ε ν := by
  rw [cover_change J h β hl hJ hb i]
  exact add_le_add le_rfl (cover_extra P K ε ν he hK hw i)

end
end IsingStability.Stopped
