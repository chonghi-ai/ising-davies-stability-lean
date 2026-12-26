import DephasingSite
import ZPinch
import FlowContraction
import IterateFlow

/-!
# Full pinching of the unperturbed torus

The diagonal subspace is invariant. For a contraction, the distance to
its diagonal after a nonnegative time t is bounded by the number of sites
times the single-site dephasing factor. No strictly positive κ is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

section Pinch
variable {V : Type} [Fintype V] [DecidableEq V] (A : Block (Spin V))

theorem fullPinch_eq_diag : spinPinch Finset.univ A = Matrix.diagonal (Matrix.diag A) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [spinPinch]
  · have hn : ¬ ∀ k, i k = j k := fun h => he (funext h)
    simp [spinPinch, hn, he]

theorem fullPinch_diag : ∀ i j, i ≠ j → spinPinch Finset.univ A i j = 0 := by
  intro i j h
  rw [fullPinch_eq_diag, Matrix.diagonal_apply_ne _ h]

theorem fullPinch_fix (ha : ∀ i j, i ≠ j → A i j = 0) : spinPinch Finset.univ A = A := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [spinPinch]
  · exact (fullPinch_diag A i j he).trans (ha i j he).symm

theorem fullPinch_hermitian (ha : A.IsHermitian) : (spinPinch Finset.univ A).IsHermitian := by
  rw [fullPinch_eq_diag]
  ext i j
  by_cases he : i = j
  · subst j
    simpa using congrArg (fun B : Block (Spin V) => B i i) ha.eq
  · simp [he, Ne.symm he]

theorem fullPinch_norm : ‖spinPinch Finset.univ A‖ ≤ ‖A‖ := by
  rw [fullPinch_eq_diag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i =>
    Matrix.norm_apply_le_l2_opNorm A i i

end Pinch

variable {d L : ℕ}

theorem zero_gen_gkls (J h β κ : ℝ) (hk : 0 ≤ κ) :
    IsGKLS (∑ i : TorusSite d L, torusSiteGen J h β κ i) :=
  .sum _ _ fun i _ => torusSiteGen_gkls J h β κ hk i

theorem zero_flow_diag (J h β κ : ℝ) (_hk : 0 ≤ κ) (t : ℝ)
    (A : Block (Spin (TorusSite d L))) (ha : ∀ i j, i ≠ j → A i j = 0) :
    ∀ i j, i ≠ j →
      EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) t A i j = 0 := by
  let D := observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)
  have hc (i : TorusSite d L) (O) : D (spinAd i true O) = spinAd i true (D O) := by
    simp only [D, dual_sum, sum_at, map_sum, torusSite_Z_comm]
  have he := spinPinch_comm Finset.univ (flowLinear D t) (fun i _ => flow_Z_comm D i (hc i) t) A
  rw [fullPinch_fix A ha] at he
  change ∀ i j, i ≠ j → flowLinear D t A i j = 0
  rw [he]
  exact fullPinch_diag _

theorem full_pinch_estimate (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) (t : ℝ) (ht : 0 ≤ t) (A : Block (Spin (TorusSite d L))) (ha : ‖A‖ ≤ 1) :
    let X := EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) t A
    ‖X - spinPinch Finset.univ X‖ ≤
      (Fintype.card (TorusSite d L) : ℝ) * Real.exp (-(dephasingRate d J h β κ) * t) := by
  intro X
  have hz (i : TorusSite d L) :
      fullZ i X ≤ Real.exp (-(dephasingRate d J h β κ) * t) * fullZ i A := by
    simpa only [familyGen, zero_smul, add_zero] using
      (dephasing_site J h β κ 0 (fun (_ : Empty) (_ : TorusSite d L) => False)
        (fun a => nomatch a) ∅ hl hJ hβ hk le_rfl (fun a => nomatch a) i
        (fun a => nomatch a) t ht A)
  refine (spinPinch_error Finset.univ X).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : TorusSite d L, Real.exp (-(dephasingRate d J h β κ) * t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_sub_le (spinAd i true A) A
      rw [spinAd_norm] at h
      have hb : fullZ i A ≤ 2 := h.trans (by linarith only [ha])
      have hu := (hz i).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
      linarith only [hu]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem small_time_factor (c α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ c * Real.exp (-α * T) ≤ δ := by
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c
  rw [mul_zero] at hlim
  obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨s/α, div_pos hs hα, ?_⟩
  rw [neg_mul, mul_div_cancel₀ _ hα.ne']
  exact le_of_lt h

theorem full_pinch_approx (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ A : Block (Spin (TorusSite d L)), ‖A‖ ≤ 1 → A.IsHermitian →
      ∃ B : Block (Spin (TorusSite d L)), ‖B‖ ≤ 1 ∧ B.IsHermitian ∧
        (∀ i j, i ≠ j → B i j = 0) ∧
        ‖EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) T A - B‖ ≤ δ := by
  obtain ⟨T,hT,ht⟩ := small_time_factor (Fintype.card (TorusSite d L)) _
    δ (dephasingRate_pos d J h β κ hk) hδ
  have hg := zero_gen_gkls (d := d) (L := L) J h β κ hk
  refine ⟨T,hT,fun A hA ha => ⟨_, (fullPinch_norm _).trans
    ((flow_contraction _ hg T hT.le A).trans hA), fullPinch_hermitian _
    (observable_flow_hermitian _ hg T _ ha), fullPinch_diag _, ?_⟩⟩
  exact (full_pinch_estimate hl J h β κ hJ hβ hk T hT.le A hA).trans ht

end
end IsingStability.Stopped
