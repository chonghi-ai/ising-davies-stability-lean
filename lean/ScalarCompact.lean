import StateDefs

/-!
# Strict contraction modulo scalar matrices on diagonal observables

Distance from the real scalar line is continuous. Maximizing it over
the image of the compact diagonal Hermitian unit ball gives a uniform
strict bound. Rescaling after each subtraction of a scalar preserves
that unit ball and yields a geometric estimate.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem diagonal_hermitian_compact (U : Type) [Fintype U] [DecidableEq U] :
    IsCompact {A : Block U | ‖A‖ ≤ 1 ∧ A.IsHermitian ∧ ∀ i j, i ≠ j → A i j = 0} := by
  refine (isCompact_closedBall (0 : Block U) 1).of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_id'.norm continuous_const).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_eq continuous_id'.matrix_conjTranspose continuous_id'
    · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_eq (continuous_id'.matrix_elem i j) continuous_const
  · intro A ha
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ha.1

variable {U : Type} [Fintype U] [DecidableEq U] (F : EndBlock U)
  (hdiag : ∀ A : Block U, (∀ i j, i ≠ j → A i j = 0) → ∀ i j, i ≠ j → F A i j = 0)
  (hherm : ∀ A : Block U, A.IsHermitian → (F A).IsHermitian)
  (hone : F 1 = 1)
  (hstrict : ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian → (∀ i j, i ≠ j → A i j = 0) →
    ∃ c : ℝ, ‖F A - c • (1 : Block U)‖ < 1)

include hstrict in
theorem scalar_uniform :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian →
      (∀ i j, i ≠ j → A i j = 0) → ∃ c : ℝ, ‖F A - c • (1 : Block U)‖ ≤ q := by
  let S := Set.range (fun c : ℝ => c • (1 : Block U))
  have hs : S.Nonempty := ⟨_, 0, rfl⟩
  have hc : Continuous (fun A => Metric.infDist (F A) S) :=
    (Metric.continuous_infDist_pt S).comp F.continuous_of_finiteDimensional
  obtain ⟨B,⟨hn,hh,hd⟩,hmax⟩ := (diagonal_hermitian_compact U).exists_isMaxOn
    ⟨0, by simp, Matrix.isHermitian_zero, fun _ _ _ => rfl⟩ hc.continuousOn
  obtain ⟨b,hb⟩ := hstrict B hn hh hd
  have ht : Metric.infDist (F B) S < 1 := by
    exact (Metric.infDist_lt_iff hs).mpr ⟨_, ⟨b,rfl⟩, by rwa [dist_eq_norm]⟩
  obtain ⟨q,hq,h1⟩ := exists_between ht
  refine ⟨q, Metric.infDist_nonneg.trans_lt hq, h1, fun A ha he h => ?_⟩
  have hi : Metric.infDist (F A) S < q := (hmax ⟨ha,he,h⟩).trans_lt hq
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := (Metric.infDist_lt_iff hs).mp hi
  rw [dist_eq_norm] at hc
  exact ⟨c,hc.le⟩

include hdiag hherm hone hstrict

theorem scalar_geometric :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (n : ℕ) (A : Block U), ‖A‖ ≤ 1 → A.IsHermitian →
      (∀ i j, i ≠ j → A i j = 0) → ∃ c : ℝ, ‖(F ^ n) A - c • (1 : Block U)‖ ≤ q^n := by
  obtain ⟨q,hq,h1,hu⟩ := scalar_uniform F hstrict
  have hone' (n : ℕ) : (F ^ n) 1 = 1 := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hone]
  refine ⟨q, hq, h1, ?_⟩
  intro n
  induction n with
  | zero =>
    intro A ha _ _
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_zero, zero_smul, sub_zero]
    exact ha
  | succ n ih =>
    intro A ha he hd
    obtain ⟨c,hc⟩ := hu A ha he hd
    let B := q⁻¹ • (F A - c • (1 : Block U))
    have hn : ‖B‖ ≤ 1 := by
      unfold B
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hq).mpr (by rwa [one_mul])
    have hh : B.IsHermitian :=
      ((hherm A he).sub (Matrix.isHermitian_one.smul (star_trivial c))).smul
        (star_trivial q⁻¹)
    have hB (i j : U) (hij : i ≠ j) : B i j = 0 := by
      simp only [B, Matrix.smul_apply, Matrix.sub_apply, hdiag A hd i j hij,
        Matrix.one_apply_ne hij, smul_zero, sub_zero]
    obtain ⟨b,hb⟩ := ih B hn hh hB
    refine ⟨c + q*b, ?_⟩
    have heq : (F ^ (n+1)) A - (c + q*b) • (1 : Block U) =
        q • ((F ^ n) B - b • (1 : Block U)) := by
      unfold B
      rw [pow_succ, mul_apply_eq_comp, map_smul, map_sub, map_smul, hone', smul_sub,
        smul_inv_smul₀ hq.ne', smul_smul, add_smul, sub_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg hq.le, pow_succ']
    exact mul_le_mul_of_nonneg_left hb hq.le

theorem scalar_iterate (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ A : Block U, ‖A‖ ≤ 1 → A.IsHermitian → (∀ i j, i ≠ j → A i j = 0) →
      ∃ c : ℝ, ‖(F ^ n) A - c • (1 : Block U)‖ ≤ δ := by
  obtain ⟨q,_,h1,hb⟩ := scalar_geometric F hdiag hherm hone hstrict
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ h1
  refine ⟨n, fun A ha he hd => ?_⟩
  obtain ⟨c,hc⟩ := hb n A ha he hd
  exact ⟨c,hc.trans hn.le⟩

end
end IsingStability.Stopped
