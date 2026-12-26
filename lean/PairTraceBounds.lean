import TraceTelescope
import DiscrepancyMass

/-!
# The two uses of the block telescope

Only survivors have equal shared spins. Exiting pairs can be discrepant
anywhere in the ball. Their estimate uses the total outgoing trace.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq W]

omit [DecidableEq C] [DecidableEq S] in
theorem mem_diffFin_iff (x y : Label C S) (i : C ⊕ S) :
    i ∈ diffFin x y ↔ i ∈ diffSites x y := mem_diffFin x y i

omit [DecidableEq W] in
theorem discrepancy_weight (y : LiveBlocks C S W) (w : C ⊕ S → ℝ) :
    (∑ z, (matrixTrace W (y z)).re * ∑ i ∈ diffFin (incl z).1 (incl z).2, w i) =
      ∑ i, discrepancyMass i y * w i := by
  simp only [diffFin, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [discrepancyMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : bit i (incl z).1 ≠ bit i (incl z).2 <;>
    simp [diffSites, h]

theorem survivor_telescope (y : LiveBlocks C S W) (hy : ∀ z, psd (y z))
    (A : Block (Label C S × W)) :
    marginalGap (survivorMarginal .first y) (survivorMarginal .second y) A ≤
      ∑ i, discrepancyMass i y * xOsc i A := by
  rw [survivorMarginal, survivorMarginal, LinearMap.comp_apply, LinearMap.comp_apply,
    push_compose, push_compose, ← discrepancy_weight y (fun i => xOsc i A)]
  exact trace_telescope_indexed incl y hy A

theorem survivor_pinch_bound (y : LiveBlocks C S W) (hy : ∀ z, psd (y z))
    (O : Block (Label C S × W)) :
    marginalGap (survivorMarginal .first y) (survivorMarginal .second y) (pinchBall O) ≤
      ∑ i : C, discrepancyMass (.inl i) y * xOsc (.inl i) O := by
  have h := survivor_telescope y hy (pinchBall O)
  rw [Fintype.sum_sum_type] at h
  simp only [discrepancyMass_shared, zero_mul, Finset.sum_const_zero, add_zero] at h
  exact h.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (xOsc_pinch_le _ _) (discrepancyMass_nonneg _ _ hy))

theorem exit_telescope (y : Bad (Spin C) (Spin S) → Block W) (hy : ∀ z, psd (y z))
    (A : Block (Label C S × W)) :
    marginalGap (outgoingMarginal .first y) (outgoingMarginal .second y) A ≤
      ∑ z, (matrixTrace W (y z)).re * ∑ i ∈ diffFin z.val.1 z.val.2, xOsc i A := by
  rw [outgoingMarginal, outgoingMarginal, LinearMap.comp_apply, LinearMap.comp_apply,
    push_compose, push_compose]
  exact trace_telescope_indexed Subtype.val y hy A

theorem exit_mass_telescope (y : Bad (Spin C) (Spin S) → Block W) (hy : ∀ z, psd (y z))
    (A : Block (Label C S × W)) :
    marginalGap (outgoingMarginal .first y) (outgoingMarginal .second y) A ≤
      (∑ z, matrixTrace W (y z)).re * ∑ i, xOsc i A := by
  rw [Complex.re_sum, Finset.sum_mul]
  refine (exit_telescope y hy A).trans (Finset.sum_le_sum fun z _ => ?_)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun i _ _ => xOsc_nonneg i A) (psd_trace_nonneg (hy z))

end
end IsingStability.Stopped
