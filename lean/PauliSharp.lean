import Lemma31

/-!
# Sharpness of the Pauli averaging inequality

For any nonempty support, a single Pauli Z on one of its sites realizes
equality. Its partial trace vanishes while only one X oscillation contributes.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (i : V)

def spinZ (i : V) : Block (Spin V) := pauliZ (fun σ : Spin V => σ i)

omit [DecidableEq V] in
theorem spinZ_hermitian : (spinZ i).IsHermitian := by
  unfold Matrix.IsHermitian
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  by_cases h : σ = τ
  · subst τ
    cases hi : σ i <;> simp [spinZ, pauliZ, hi]
  · simp [spinZ, pauliZ, h, Ne.symm h]

theorem spinZ_norm : ‖spinZ i‖ = 1 := by
  rw [spinZ, pauliZ, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) ?_
  · intro σ
    cases σ i <;> simp
  · have h := norm_le_pi_norm (fun σ : Spin V => if σ i then (1 : ℂ) else -1) (fun _ => true)
    simpa using h

theorem spinZ_Z (j : V) : spinAd j true (spinZ i) = spinZ i := by
  ext σ τ
  rw [spinAd_Z_apply]
  by_cases h : σ = τ
  · subst τ
    simp
  · simp [spinZ, pauliZ, h]

theorem spinZ_X (j : V) : spinAd j false (spinZ i) = if j = i then -spinZ i else spinZ i := by
  ext σ τ
  rw [spinAd_X_apply]
  by_cases h : σ = τ
  · subst τ
    by_cases hj : j = i
    · subst j
      cases hi : σ i <;> simp [spinZ, pauliZ, fullFlip, hi]
    · simp [spinZ, pauliZ, fullFlip, hj, Ne.symm hj]
  · have hn : fullFlip j σ ≠ fullFlip j τ := (fullFlip j).injective.ne h
    split <;> simp [spinZ, pauliZ, h, hn]

theorem spinZ_q (j : V) : fullQ j (spinZ i) = if j = i then 2 else 0 := by
  rw [fullQ_spinAd, spinZ_Z, spinZ_X, sub_self, norm_zero, add_zero]
  split
  · rw [show -spinZ i - spinZ i = -((2:ℝ) • spinZ i) by module, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), spinZ_norm, mul_one]
  · rw [sub_self, norm_zero]

variable (P : V → Prop) [DecidablePred P] (hi : P i)

include hi in
theorem spinZ_average : pauliAverage P (spinZ i) = 0 := by
  have h (s t : Spin {j // ¬ P j}) : sectorMean P (spinZ i) s t = 0 := by
    have he := sectorMean_spinAd P i hi false (spinZ i) s t
    rw [spinZ_X, ite_eq_left rfl, sectorMean, sectorMean, map_neg, map_neg, map_neg,
      mul_neg] at he
    exact neg_eq_self.mp he
  ext σ τ
  simp [pauliAverage, h]

include hi in
theorem spinZ_extremizer :
    ‖spinZ i - pauliAverage P (spinZ i)‖ = 1 ∧
      (∑ k ∈ Finset.univ.filter P, fullQ k (spinZ i)) = 2 := by
  constructor
  · rw [spinZ_average i P hi, sub_zero, spinZ_norm]
  · simp [spinZ_q, hi]

include hi in
theorem pauli_average_sharp (c : ℝ) :
    (∀ O : Block (Spin V),
      ‖O - pauliAverage P O‖ ≤ c * ∑ k ∈ Finset.univ.filter P, fullQ k O) ↔ 1/2 ≤ c := by
  constructor
  · intro hc
    have h := hc (spinZ i)
    obtain ⟨hd,hq⟩ := spinZ_extremizer i P hi
    rw [hd,hq] at h
    linarith
  · intro hc O
    exact (pauli_average_bound P O).trans (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun k _ => fullQ_nonneg k O))

include hi in
theorem pauli_average_sharp_hermitian (c : ℝ) :
    (∀ O : Block (Spin V), O.IsHermitian →
      ‖O - pauliAverage P O‖ ≤ c * ∑ k ∈ Finset.univ.filter P, fullQ k O) ↔ 1/2 ≤ c := by
  constructor
  · intro hc
    have h := hc (spinZ i) (spinZ_hermitian i)
    obtain ⟨hd,hq⟩ := spinZ_extremizer i P hi
    rw [hd,hq] at h
    linarith
  · exact fun hc O _ => (pauli_average_sharp i P hi c).mpr hc O

end
end IsingStability.Stopped
