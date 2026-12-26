import PauliAverage

/-!
# Lemma 3.1 for the normalized partial trace

All estimates hold on arbitrary finite spin sets and for observables
without a Hermiticity assumption. Empty and full supports are included.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sectorMean_normalization (P : V → Prop) [DecidablePred P]
    (O : Block (Spin V)) (s t : Spin {i // ¬ P i}) :
    sectorMean P O s t = ((2:ℂ) ^ (Finset.univ.filter P).card)⁻¹ *
      matrixTrace _ (exteriorSector s t (relabelBlock (supportSplit P) O)) := by
  rw [sectorMean]
  have hc : Fintype.card (Spin {i // P i}) = 2 ^ (Finset.univ.filter P).card := by
    unfold Spin
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  rw [hc]
  push_cast
  rfl

def normalizedSpinTrace (O : Block (Spin V)) : ℂ :=
  ((2:ℂ) ^ Fintype.card V)⁻¹ * matrixTrace _ O

variable (O : Block (Spin V))

theorem sectorMean_all (s t : Spin {_i : V // ¬ True}) :
    sectorMean (fun _ => True) O s t = normalizedSpinTrace O := by
  rw [sectorMean_normalization, normalizedSpinTrace, Finset.filter_true,
    Finset.card_univ, matrixTrace_apply, matrixTrace_apply]
  congr 1
  let e : Spin {_i : V // True} ≃ Spin V := {
    toFun := fun a i => a ⟨i,trivial⟩
    invFun := fun σ i => σ i.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h (u : Spin {_i : V // ¬ True}) :
      (supportSplit (fun _ : V => True)).symm (u,a) = e a := by
    apply (supportSplit (fun _ : V => True)).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact False.elim (i.property trivial)
    · rfl
  rw [exteriorSector_apply, relabelBlock_apply, h, h]

theorem pauliAverage_all :
    pauliAverage (fun _ => True) O = normalizedSpinTrace O • (1 : Block (Spin V)) := by
  ext σ τ
  have h : (supportSplit (fun _ : V => True) σ).2 =
      (supportSplit (fun _ : V => True) τ).2 ↔ σ = τ :=
    ⟨fun h => funext fun i => congrFun h ⟨i,trivial⟩, fun h => h ▸ rfl⟩
  simp [pauliAverage, h, sectorMean_all, Matrix.one_apply]

theorem pauli_global_bound :
    ‖O - normalizedSpinTrace O • (1 : Block (Spin V))‖ ≤ (1/2:ℝ) * ∑ k, fullQ k O := by
  simpa only [pauliAverage_all, Finset.filter_true] using
    pauli_average_bound (fun _ => True) O

theorem fullQ_sum_upper :
    (∑ k, fullQ k O) ≤ 4 * (Fintype.card V : ℝ) * ‖O‖ := by
  refine (Finset.sum_le_sum fun i _ => fullQ_upper i O).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm, mul_assoc]

theorem pauli_averaging (P : V → Prop) [DecidablePred P] (A : Block (Spin V)) :
    ‖A - pauliAverage P A‖ ≤ (1/2:ℝ) * (∑ k ∈ Finset.univ.filter P, fullQ k A) ∧
    ‖A - normalizedSpinTrace A • (1 : Block (Spin V))‖ ≤ (1/2:ℝ) * (∑ k, fullQ k A) ∧
    (∑ k, fullQ k A) ≤ 4 * (Fintype.card V : ℝ) * ‖A‖ :=
  ⟨pauli_average_bound P A, pauli_global_bound A, fullQ_sum_upper A⟩

end
end IsingStability.Stopped
