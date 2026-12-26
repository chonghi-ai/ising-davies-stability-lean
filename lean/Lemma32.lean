import ObservableNorm
import PauliAverage
import SupportDual
import SupportPatch

/-!
# Local maps and their Pauli commutators

A single estimate suffices for both input and conjugated input. Their
sitewise Q profiles agree. This avoids having to establish a separate
norm bound for every conjugated difference of generators.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]

theorem local_bound_of_average (D : EndBlock (Spin V)) (w : ℝ) (hw : 0 ≤ w)
    (hD : ∀ O, ‖D O‖ ≤ w * ‖O‖) (hz : ∀ O, D (pauliAverage P O) = 0)
    (O : Block (Spin V)) :
    ‖D O‖ ≤ (1/2:ℝ) * w * ∑ l ∈ Finset.univ.filter P, fullQ l O := by
  calc
    ‖D O‖ = ‖D (O - pauliAverage P O)‖ := by rw [map_sub, hz, sub_zero]
    _ ≤ w * ‖O - pauliAverage P O‖ := hD _
    _ ≤ w * ((1/2:ℝ) * ∑ l ∈ Finset.univ.filter P, fullQ l O) :=
      mul_le_mul_of_nonneg_left (pauli_average_bound P O) hw
    _ = _ := by ring

/-- Lemma 3.2 with the induced norm of the extension on the full system. -/
theorem local_map_bound
    (G : Block (Spin {i // P i}) →ₗ[ℂ] Block (Spin {i // P i})) (hg : G 1 = 0)
    (O : Block (Spin V)) :
    ‖onSupport P (G.restrictScalars ℝ) O‖ ≤
      (1/2:ℝ) * inducedNorm (onSupport P (G.restrictScalars ℝ)) *
        ∑ k ∈ Finset.univ.filter P, fullQ k O := by
  refine local_bound_of_average P _ _ (inducedNorm_nonneg _) (inducedNorm_bound _)
    (onSupport_average_zero P _ ?_) O
  intro c
  change G (c • (1 : Block (Spin {i // P i}))) = 0
  rw [map_smul, hg, smul_zero]

theorem perturb_average_zero (K : EndBlock (Spin {i // P i})) (hk : IsGKLS K)
    (O : Block (Spin V)) :
    observableDual (onSupport P K) (pauliAverage P O) = 0 := by
  rw [observableDual_onSupport P K hk]
  exact onSupport_average_zero P _ (fun c => by
    rw [dual_map_csmul, observableDual_one K hk, smul_zero]) O

theorem perturb_local_bound (K : EndBlock (Spin {i // P i})) (hk : IsGKLS K)
    (O : Block (Spin V)) :
    ‖observableDual (onSupport P K) O‖ ≤ (1/2:ℝ) * inducedNorm (observableDual (onSupport P K)) *
      ∑ k ∈ Finset.univ.filter P, fullQ k O :=
  local_bound_of_average P _ _ (inducedNorm_nonneg _) (inducedNorm_bound _)
    (perturb_average_zero P K hk) O

def spinDefect (D : EndBlock (Spin V)) (k : V) (z : Bool) (O : Block (Spin V)) :=
  spinAd k z (D O) - D (spinAd k z O)

theorem local_defect_bound (D : EndBlock (Spin V)) (w : ℝ) (hw : 0 ≤ w)
    (hD : ∀ O, ‖D O‖ ≤ w * ‖O‖) (hz : ∀ O, D (pauliAverage P O) = 0)
    (hc : ∀ k, ¬ P k → ∀ z O, D (spinAd k z O) = spinAd k z (D O))
    (k : V) (z : Bool) (O : Block (Spin V)) :
    ‖spinDefect D k z O‖ ≤
      ∑ l, (if P k ∧ P l then w else 0) * fullQ l O := by
  unfold spinDefect
  by_cases hk : P k
  · have he := local_bound_of_average P D w hw hD hz
    refine (norm_sub_le _ _).trans ?_
    rw [spinAd_norm]
    refine (add_le_add (he O) (he (spinAd k z O))).trans ?_
    simp only [fullQ_spinAd_eq, hk, true_and, ite_mul, zero_mul, ← Finset.sum_filter,
      ← Finset.mul_sum]
    exact le_of_eq (by ring)
  · simp [hc k hk, hk]

theorem perturb_defect_bound (K : EndBlock (Spin {i // P i})) (hk : IsGKLS K)
    (k : V) (z : Bool) (O : Block (Spin V)) :
    ‖spinDefect (observableDual (onSupport P K)) k z O‖ ≤
      ∑ l, (if P k ∧ P l then inducedNorm (observableDual (onSupport P K)) else 0) *
        fullQ l O := by
  refine local_defect_bound P _ _ (inducedNorm_nonneg _) (inducedNorm_bound _)
    (perturb_average_zero P K hk) ?_ k z O
  intro i hi b M
  rw [observableDual_onSupport P K hk]
  exact support_disjoint_comm P _ i hi b M

end
end IsingStability.Stopped
