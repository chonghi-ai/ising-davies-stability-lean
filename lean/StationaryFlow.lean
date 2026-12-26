import FlowBackward
import TaggedContinuous
import TaggedMaps

/-!
# Differentiation and the time average of a finite flow

The integral of the orbit is taken in the operator norm. Applying the
generator to it gives exactly the difference of the endpoints.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U) (ρ : Block U)

theorem orbit_deriv (t : ℝ) :
    HasDerivAt (fun u => EntryFlow.flow D u ρ) (D (EntryFlow.flow D t ρ)) t := by
  have hd := (entryFlow_deriv_zero D (EntryFlow.flow D t ρ)).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun u => ?_
  rw [Function.comp_apply, ← EntryFlow.add, sub_add_cancel]

theorem orbit_continuous : Continuous (fun t => EntryFlow.flow D t ρ) :=
  continuous_iff_continuousAt.mpr fun t => (orbit_deriv D ρ t).continuousAt

theorem orbit_integrable (T : ℝ) (hT : 0 ≤ T) :
    HasTaggedIntegral T (fun t => EntryFlow.flow D t ρ)
      (taggedIntegral T (fun t => EntryFlow.flow D t ρ)) :=
  continuousOn_hasTaggedIntegral _ (orbit_continuous D ρ).continuousOn hT

theorem orbit_integral_generator (T : ℝ) (hT : 0 ≤ T) :
    D (taggedIntegral T (fun t => EntryFlow.flow D t ρ)) = EntryFlow.flow D T ρ - ρ := by
  have hi := tagged_ftc hT (orbit_deriv D ρ)
    (D.toContinuousLinearMap.continuous.comp (orbit_continuous D ρ))
  rw [entryFlow_at_zero] at hi
  exact ((orbit_integrable D ρ T hT).map D.toContinuousLinearMap).unique hi hT

omit [DecidableEq U] in
theorem fixed_of_generator_zero (h : D ρ = 0) (t : ℝ) : EntryFlow.flow D t ρ = ρ := by
  ext i j
  refine (EntryFlow.hasSum D t ρ i j).unique ?_
  have hp (n : ℕ) : (t ^ n / (n.factorial : ℝ)) • ((D ^ n) ρ i j) =
      if n = 0 then ρ i j else 0 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ D, mul_apply_eq_comp, h, map_zero]
      simp
  simp only [hp]
  exact hasSum_ite_eq 0 _

theorem generator_zero_of_fixed (h : ∀ t : ℝ, 0 ≤ t → EntryFlow.flow D t ρ = ρ) : D ρ = 0 := by
  have hd := (entryFlow_deriv_zero D ρ).tendsto_slope_zero_right
  refine tendsto_nhds_unique hd (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [zero_add, h t (le_of_lt (show 0 < t from ht)), entryFlow_at_zero, sub_self, smul_zero]

end
end IsingStability.Stopped
