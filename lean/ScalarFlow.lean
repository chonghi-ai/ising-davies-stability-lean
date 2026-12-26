import MixingResult
import ScalarCompact

/-!
# From the strong maximum principle to trace contraction at a finite time

First approximate every evolved test by a diagonal test. Then apply
the diagonal contraction for a common number of steps. Neither time
depends on the input or the perturbation.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
theorem unit_flow_power (G : EndBlock U) (n : ℕ) (A : Block U) :
    (flowLinear G 1 ^ n) A = EntryFlow.flow G (n:ℝ) A := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, entryFlow_at_zero]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, flowLinear_apply, ← EntryFlow.add, Nat.cast_succ,
      add_comm (1:ℝ)]

theorem observable_flow_one (D : EndBlock U) (hD : IsGKLS D) (t : ℝ) :
    EntryFlow.flow (observableDual D) t 1 = 1 := by
  rw [← flowDual_eq_exp D hD]
  apply flowDual_unique D hD
  intro M
  rw [Matrix.mul_one, Matrix.mul_one, gkls_trace D hD]

theorem centered_pair_test (ρ σ A : Block U) (hρ : IsState ρ) (hσ : IsState σ) (c : ℝ) :
    ‖matrixTrace U ((ρ - σ) * A)‖ ≤ 2 * ‖A - c • (1 : Block U)‖ := by
  let B := A - c • (1 : Block U)
  have he : matrixTrace U ((ρ - σ) * B) = matrixTrace U ((ρ - σ) * A) := by
    unfold B
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, map_sub, map_smul, map_sub,
      hρ.2, hσ.2, sub_self, smul_zero, sub_zero]
  rw [← he, Matrix.sub_mul, map_sub, two_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (psd_trace_mul_bound ρ B hρ.1)
    (psd_trace_mul_bound σ B hσ.1)).trans ?_)
  rw [hρ.2,hσ.2,Complex.one_re,one_mul]

theorem pair_from_scalar (D : EndBlock U) (hD : IsGKLS D) (T : ℝ) (hT : 0 ≤ T)
    (δ : ℝ) (h : ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian → ∃ c : ℝ,
      ‖EntryFlow.flow (observableDual D) T A - c • (1 : Block U)‖ ≤ δ)
    (ρ σ : Block U) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D T ρ - EntryFlow.flow D T σ) ≤ 2 * δ := by
  refine traceNorm_le_hermitian _ ((state_hermitian (state_flow D hD T hT ρ hρ)).sub
    (state_hermitian (state_flow D hD T hT σ hσ))) _ fun A hA ha => ?_
  obtain ⟨c,hc⟩ := h A ha hA
  rw [Matrix.sub_mul, map_sub, trace_flow_dual_real D hD, trace_flow_dual_real D hD,
    ← map_sub, ← Matrix.sub_mul, flowDual_eq_exp D hD]
  exact (centered_pair_test ρ σ _ hρ hσ c).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem diagonal_to_pair (D : EndBlock U) (hD : IsGKLS D)
    (hdiag : ∀ A : Block U, (∀ i j, i ≠ j → A i j = 0) → ∀ i j, i ≠ j →
      EntryFlow.flow (observableDual D) 1 A i j = 0)
    (hstrict : ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian → (∀ i j, i ≠ j → A i j = 0) →
      ∃ c : ℝ, ‖EntryFlow.flow (observableDual D) 1 A - c • (1 : Block U)‖ < 1)
    (hp : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian →
      ∃ B : Block U, ‖B‖ ≤ 1 ∧ B.IsHermitian ∧ (∀ i j, i ≠ j → B i j = 0) ∧
        ‖EntryFlow.flow (observableDual D) T A - B‖ ≤ δ)
    (a : ℝ) (ha : 0 < a) :
    ∃ t : ℝ, 0 < t ∧ ∀ ρ σ, IsState ρ → IsState σ →
      traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤ a := by
  have hd : 0 < a/4 := by positivity
  obtain ⟨T,hT,hB⟩ := hp _ hd
  let G := observableDual D
  obtain ⟨n,hn⟩ := scalar_iterate (flowLinear G 1) hdiag (observable_flow_hermitian D hD 1)
    (observable_flow_one D hD 1) hstrict _ hd
  have ht : 0 < (n:ℝ) + T := by positivity
  refine ⟨_,ht,?_⟩
  have hb : ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian → ∃ c : ℝ,
      ‖EntryFlow.flow G ((n:ℝ)+T) A - c • (1 : Block U)‖ ≤ a/2 := by
    intro A ha' he
    obtain ⟨B,hb,he',hd',hclose⟩ := hB A ha' he
    obtain ⟨c,hc⟩ := hn B hb he' hd'
    rw [unit_flow_power] at hc
    refine ⟨c,?_⟩
    rw [EntryFlow.add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (EntryFlow.flow G n B) _).trans ?_
    have hdiff := (flow_contraction D hD n (by positivity) _).trans hclose
    rw [show EntryFlow.flow G n (EntryFlow.flow G T A) - EntryFlow.flow G n B =
          EntryFlow.flow G n (EntryFlow.flow G T A - B) from
          (map_sub (flowLinear G n) _ _).symm]
    exact (add_le_add hdiff hc).trans_eq (by ring)
  intro ρ σ hρ hσ
  exact (pair_from_scalar D hD _ ht.le _ hb ρ σ hρ hσ).trans_eq (by ring)

end
end IsingStability.Stopped
