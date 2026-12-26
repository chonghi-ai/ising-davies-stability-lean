import Lemma34
import PauliSharp
import TaggedInitial

/-!
# Testing the coefficient in the forcing term at time zero

At a Z-invariant observable the first right derivative of the Z
oscillation is the norm of the generator defect. This uses the
operator derivative before taking the norm.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

theorem initial_fullZ {V : Type} [Fintype V] [DecidableEq V]
    (D : EndBlock (Spin V)) (i : V) (O : Block (Spin V)) (h : spinAd i true O = O) :
    Tendsto (fun t => fullZ i (EntryFlow.flow D t O) / t) (𝓝[>] (0:ℝ))
      (𝓝 ‖spinDefect D i true O‖) := by
  have hd := entryFlow_deriv_zero D O
  have ha := (spinAd i true).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have hs : HasDerivAt
      (fun t => spinAd i true (EntryFlow.flow D t O) - EntryFlow.flow D t O)
      (spinDefect D i true O) 0 := by
    rw [spinDefect, h]
    exact ha.sub hd
  apply hs.tendsto_slope_zero_right.norm.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [zero_add, entryFlow_at_zero, h, sub_self, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos ht, ← div_eq_inv_mul]
  rfl

variable {d L : ℕ} (i : TorusSite d L)

theorem totalZ_spinZ : totalZ (spinZ i) = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  change ‖spinAd k true (spinZ i) - spinZ i‖ = 0
  rw [spinZ_Z, sub_self, norm_zero]

theorem totalQ_spinZ : totalQ (spinZ i) = 2 := by simp [totalQ, spinZ_q]

theorem initial_forcing_test (D : EndBlock (Spin (TorusSite d L))) (c : ℝ)
    (h : ∀ t, 0 < t → totalZ (EntryFlow.flow D t (spinZ i)) ≤
      c * taggedIntegral t (fun s => totalQ (EntryFlow.flow D s (spinZ i)))) :
    ‖spinDefect D i true (spinZ i)‖ ≤ c * 2 := by
  have hu := (tagged_initial _ (flow_totalQ_cont (spinZ i) D)).const_mul c
  rw [entryFlow_at_zero, totalQ_spinZ] at hu
  apply le_of_tendsto_of_tendsto (initial_fullZ D i (spinZ i) (spinZ_Z i i)) hu
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ (h t ht)) ht.le
  exact Finset.single_le_sum (f := fun k => fullZ k (EntryFlow.flow D t (spinZ i)))
    (fun k _ => fullZ_nonneg k _) (Finset.mem_univ i)

end
end IsingStability.Stopped
