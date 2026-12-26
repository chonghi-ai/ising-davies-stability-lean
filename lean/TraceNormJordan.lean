import StateDefs
import JordanParts

/-!
# The full trace norm, its spectral formula and a Hermitian optimizer

The supremum uses arbitrary operator-norm contractions. Hermitian tests
suffice on Hermitian inputs by a sign witness, with no factor of two.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

def traceTests (Y : Block U) : Set ℝ :=
  {r | ∃ A : Block U, ‖A‖ ≤ 1 ∧ ‖matrixTrace U (Y * A)‖ = r}

def traceNorm (Y : Block U) : ℝ := sSup (traceTests Y)

theorem zero_mem_traceTests (Y : Block U) : 0 ∈ traceTests Y :=
  ⟨0, by simp, by simp⟩

theorem traceTests_bdd (Y : Block U) : BddAbove (traceTests Y) := by
  refine ⟨∑ _i : U, ‖Y‖, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  rw [matrixTrace_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Matrix.norm_apply_le_l2_opNorm (Y * A) i i).trans
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hA))

theorem traceNorm_test (Y A : Block U) (hA : ‖A‖ ≤ 1) :
    ‖matrixTrace U (Y * A)‖ ≤ traceNorm Y :=
  le_csSup (traceTests_bdd Y) ⟨A, hA, rfl⟩

theorem traceNorm_nonneg (Y : Block U) : 0 ≤ traceNorm Y :=
  le_csSup (traceTests_bdd Y) (zero_mem_traceTests Y)

theorem traceNorm_le (Y : Block U) (C : ℝ)
    (hb : ∀ A : Block U, ‖A‖ ≤ 1 → ‖matrixTrace U (Y * A)‖ ≤ C) :
    traceNorm Y ≤ C := by
  refine csSup_le ⟨_, zero_mem_traceTests Y⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  exact hb A hA

theorem traceNorm_zero (U : Type) [Fintype U] [DecidableEq U] :
    traceNorm (0 : Block U) = 0 :=
  le_antisymm (traceNorm_le _ _ fun A _ => by simp) (traceNorm_nonneg _)

theorem traceNorm_sub_le (X Y : Block U) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  apply traceNorm_le
  intro A hA
  rw [Matrix.sub_mul, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (traceNorm_test X A hA) (traceNorm_test Y A hA))

theorem traceNorm_smul_le (r : ℝ) (Y : Block U) : traceNorm (r • Y) ≤ |r| * traceNorm Y := by
  apply traceNorm_le
  intro A hA
  rw [Matrix.smul_mul, map_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (traceNorm_test Y A hA) (abs_nonneg _)

theorem traceNorm_smul (r : ℝ) (Y : Block U) : traceNorm (r • Y) = |r| * traceNorm Y := by
  refine le_antisymm (traceNorm_smul_le r Y) ?_
  by_cases hr : r = 0
  · simp [hr, traceNorm_zero]
  have h := traceNorm_smul_le r⁻¹ (r • Y)
  rw [inv_smul_smul₀ hr, abs_inv] at h
  exact (le_inv_mul_iff₀ (abs_pos.mpr hr)).mp h

theorem traceNorm_psd_le (P : Block U) (hp : psd P) :
    traceNorm P ≤ (matrixTrace U P).re := by
  apply traceNorm_le
  intro A hA
  exact (psd_trace_mul_bound _ A hp).trans
    (mul_le_of_le_one_right (psd_trace_nonneg hp) hA)

theorem traceNorm_jordan (Y : Block U) (hy : Y.IsHermitian) :
    ∃ P N A : Block U, psd P ∧ psd N ∧ P * N = 0 ∧ Y = P - N ∧
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ ‖matrixTrace U (Y * A)‖ = traceNorm Y ∧
      traceNorm Y = (matrixTrace U P).re + (matrixTrace U N).re ∧
      traceNorm Y = ∑ i, |hy.eigenvalues i| := by
  obtain ⟨P,N,A,hp,hn,ho,hy',ha,hb,htr,he⟩ := jordan_parts Y hy
  have h : traceNorm Y = (matrixTrace U P).re + (matrixTrace U N).re := by
    refine le_antisymm ?_ (htr ▸ traceNorm_test Y A hb)
    rw [hy']
    exact (traceNorm_sub_le P N).trans
      (add_le_add (traceNorm_psd_le P hp) (traceNorm_psd_le N hn))
  exact ⟨P,N,A,hp,hn,ho,hy',ha,hb,htr.trans h.symm,h,h.trans he⟩

theorem traceNorm_parts (Y : Block U) (hy : Y.IsHermitian) :
    ∃ P N : Block U, psd P ∧ psd N ∧ P * N = 0 ∧ Y = P - N ∧
      traceNorm Y = (matrixTrace U P).re + (matrixTrace U N).re := by
  obtain ⟨P,N,_,hp,hn,ho,h,_,_,_,ht,_⟩ := traceNorm_jordan Y hy
  exact ⟨P,N,hp,hn,ho,h,ht⟩

theorem traceNorm_attains (Y : Block U) (hy : Y.IsHermitian) :
    ∃ A : Block U, A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ ‖matrixTrace U (Y * A)‖ = traceNorm Y := by
  obtain ⟨_,_,A,_,_,_,_,ha,hb,h,_⟩ := traceNorm_jordan Y hy
  exact ⟨A,ha,hb,h⟩

theorem traceNorm_le_hermitian (Y : Block U) (hy : Y.IsHermitian) (C : ℝ)
    (hb : ∀ A : Block U, A.IsHermitian → ‖A‖ ≤ 1 → ‖matrixTrace U (Y * A)‖ ≤ C) :
    traceNorm Y ≤ C := by
  obtain ⟨A,ha,h,htr⟩ := traceNorm_attains Y hy
  exact htr ▸ hb A ha h

theorem traceNorm_spectral (Y : Block U) (hy : Y.IsHermitian) :
    traceNorm Y = ∑ i, |hy.eigenvalues i| := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := traceNorm_jordan Y hy
  exact h

theorem traceNorm_psd (P : Block U) (hp : psd P) : traceNorm P = (matrixTrace U P).re := by
  have h : P.IsHermitian := hp.1
  change traceNorm P = P.trace.re
  rw [traceNorm_spectral P h, h.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (psd_eigenvalue_nonneg P hp h i)

theorem traceNorm_state (ρ : Block U) (hρ : IsState ρ) : traceNorm ρ = 1 := by
  rw [traceNorm_psd _ hρ.1, hρ.2, Complex.one_re]

theorem opNorm_le_traceNorm (Y : Block U) (hy : Y.IsHermitian) : ‖Y‖ ≤ traceNorm Y := by
  rw [hermitian_norm_eigenvalues Y hy]
  apply (pi_norm_le_iff_of_nonneg (traceNorm_nonneg Y)).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs, traceNorm_spectral Y hy]
  exact Finset.single_le_sum (f := fun j => |hy.eigenvalues j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

end
end IsingStability.Stopped
