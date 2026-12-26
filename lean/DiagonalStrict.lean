import ObservableNorm
import TorusDavies
import FlowBackward
import PauliFixed

/-!
# Strict contraction modulo scalars at diagonal outputs

At an extremal diagonal entry at time one, the left derivative is
nonnegative.  The diagonal generator is a sum of nonpositive flip
increments with strictly positive rates.  Each increment vanishes,
and single-spin flips connect the whole configuration space.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

section General
variable {U : Type} [Fintype U] [DecidableEq U]

private theorem entry_left_derivative (D : EndBlock U) (hD : IsGKLS D)
    (A : Block U) (hA : ‖A‖ ≤ 1) (B : Block U)
    (hB : B = EntryFlow.flow (observableDual D) 1 A) (σ : U) (hσ : (B σ σ).re = 1) :
    0 ≤ (observableDual D B σ σ).re := by
  have hd : HasDerivAt (fun t => (EntryFlow.flow (observableDual D) t B σ σ).re)
      (observableDual D B σ σ).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (EntryFlow.deriv _ _ _ _)
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [eventually_mem_nhdsWithin,
    (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  rw [zero_add, entryFlow_at_zero, hσ, smul_eq_mul]
  refine mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt (show t < 0 from ht)))
    (sub_nonpos.mpr ?_)
  rw [hB, ← EntryFlow.add]
  exact (Complex.re_le_norm _).trans ((Matrix.norm_apply_le_l2_opNorm _ _ _).trans
    ((flow_contraction D hD _ (by linarith only [ht']) A).trans hA))

private theorem strict_of_extremes (B : Block U) (hn : ‖B‖ ≤ 1) (hb : B.IsHermitian)
    (hd : ∀ i j, i ≠ j → B i j = 0)
    (he : ∀ i, |(B i i).re| = 1 → ∀ j, (B j j).re = (B i i).re) :
    ∃ c : ℝ, ‖B - c • (1 : Block U)‖ < 1 := by
  have hr (i : U) : B i i = ((B i i).re : ℂ) :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (hb.apply i i))
  by_cases hm : ∃ i, |(B i i).re| = 1
  · obtain ⟨i, hi⟩ := hm
    have hc : B = (B i i).re • (1 : Block U) := by
      ext j k
      by_cases hj : j = k
      · subst k
        rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one, ← he i hi j]
        exact hr j
      · rw [hd j k hj, Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero]
    exact ⟨_, by rw [← hc, sub_self, norm_zero]; exact zero_lt_one⟩
  · refine ⟨0, ?_⟩
    have hb' : B = Matrix.diagonal (fun i => B i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
      · rw [hd i j hij, Matrix.diagonal_apply_ne _ hij]
    rw [zero_smul, sub_zero, hb', Matrix.l2_opNorm_diagonal, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [hr i, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_ne ((Complex.abs_re_le_norm _).trans
      ((Matrix.norm_apply_le_l2_opNorm B i i).trans hn)) (fun h => hm ⟨i,h⟩)

end General

variable {d L : ℕ} (J h β κ : ℝ)

theorem torus_diagonal_generator (B : Block (Spin (TorusSite d L))) (σ : Spin (TorusSite d L)) :
    (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i) B σ σ).re =
    ∑ i, isingRate β (torusLoss J h i σ) *
      ((B (fullFlip i σ) (fullFlip i σ)).re - (B σ σ).re) := by
  rw [dual_sum, sum_at, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusSiteGen_dual, heisenbergSite_apply _ _ _ _ _ (fullFlip_involutive i)
    (fun τ => by simp [fullFlip])]
  simp only [and_self, ↓reduceIte, zero_smul, sub_zero, Complex.sub_re,
    Complex.smul_re, smul_eq_mul]
  ring

theorem diagonal_maximum (hk : 0 ≤ κ)
    (A : Block (Spin (TorusSite d L))) (hA : ‖A‖ ≤ 1)
    (B : Block (Spin (TorusSite d L)))
    (hB : B = EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) 1 A)
    (σ : Spin (TorusSite d L)) (hσ : (B σ σ).re = 1) (τ : Spin (TorusSite d L)) :
    (B τ τ).re = 1 := by
  let D := ∑ i : TorusSite d L, torusSiteGen J h β κ i
  have hD : IsGKLS D := IsGKLS.sum _ _ (fun i _ => torusSiteGen_gkls J h β κ hk i)
  have hn : ‖B‖ ≤ 1 := by
    rw [hB]
    exact (flow_contraction D hD 1 zero_le_one A).trans hA
  have hflip (i : TorusSite d L) (x : Spin (TorusSite d L)) (hx : (B x x).re = 1) :
      (B (fullFlip i x) (fullFlip i x)).re = 1 := by
    have hg := entry_left_derivative D hD A hA B hB x hx
    unfold D at hg
    rw [torus_diagonal_generator, hx] at hg
    have hl (j : TorusSite d L) (_ : j ∈ Finset.univ) :
        isingRate β (torusLoss J h j x) *
          ((B (fullFlip j x) (fullFlip j x)).re - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (isingRate_pos _ _).le
        (sub_nonpos.mpr ((Complex.re_le_norm _).trans
          ((Matrix.norm_apply_le_l2_opNorm B _ _).trans hn)))
    have he := (Finset.sum_eq_zero_iff_of_nonpos hl).mp
      (le_antisymm (Finset.sum_nonpos hl) hg) i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (isingRate_pos _ _).ne')
  let f : Spin (TorusSite d L) → ℂ := fun x => if (B x x).re = 1 then 1 else 0
  have hf (i : TorusSite d L) (x : Spin (TorusSite d L)) : f (fullFlip i x) = f x := by
    have he : (B (fullFlip i x) (fullFlip i x)).re = 1 ↔ (B x x).re = 1 := by
      refine ⟨fun h' => ?_, hflip i x⟩
      simpa only [fullFlip_involutive i x] using hflip i _ h'
    simp only [f, he]
  have he := fullFlip_constant f hf τ σ
  simpa [f, hσ] using he

theorem diagonal_strict (hk : 0 ≤ κ)
    (A : Block (Spin (TorusSite d L))) (hA : ‖A‖ ≤ 1)
    (B : Block (Spin (TorusSite d L)))
    (hB : B = EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) 1 A)
    (hb : B.IsHermitian) (hd : ∀ i j, i ≠ j → B i j = 0) :
    ∃ c : ℝ, ‖B - c • (1 : Block (Spin (TorusSite d L)))‖ < 1 := by
  let D := ∑ i : TorusSite d L, torusSiteGen J h β κ i
  have hD : IsGKLS D := IsGKLS.sum _ _ (fun i _ => torusSiteGen_gkls J h β κ hk i)
  have hn : ‖B‖ ≤ 1 := by
    rw [hB]
    exact (flow_contraction D hD 1 zero_le_one A).trans hA
  refine strict_of_extremes B hn hb hd ?_
  intro i hi j
  rcases (abs_eq zero_le_one).mp hi with hp | hm
  · rw [hp]
    exact diagonal_maximum J h β κ hk A hA B hB i hp j
  · have he : -B = EntryFlow.flow (observableDual D) 1 (-A) := by
      rw [hB]
      exact (map_neg (flowLinear (observableDual D) 1) A).symm
    have hneg := diagonal_maximum J h β κ hk (-A) ((norm_neg A).le.trans hA) (-B) he i
      (by rw [Matrix.neg_apply, Complex.neg_re, hm, neg_neg]) j
    rw [Matrix.neg_apply, Complex.neg_re] at hneg
    exact (neg_eq_iff_eq_neg.mp hneg).trans hm.symm

end
end IsingStability.Stopped
