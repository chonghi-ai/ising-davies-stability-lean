import CoherentGibbs
import MaskComm
import HeatDiagonal

/-! # Exact evolution of paired entries in a common field sector -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
  (τ υ : Spin (TorusSite d L)) (hf : frozenField (activeSites A) τ = frozenField (activeSites A) υ)
  (hk : κ = 0 ∨ τ = υ)
include hf hk

theorem regionDual_paired (O : Block (Spin ↥A)) (x : Spin ↥(activeSites A)) :
    observableDual (regionSubsystem J h β κ A) O (regionJoin A τ x) (regionJoin A υ x) =
      ∑ i, frozenRate J h β (activeSites A) τ i x •
        (O (regionJoin A τ (fullFlip i x)) (regionJoin A υ (fullFlip i x)) -
          O (regionJoin A τ x) (regionJoin A υ x)) := by
  simp only [regionSubsystem,dual_add,dual_smul,dual_sum,LinearMap.add_apply,
    LinearMap.smul_apply,sum_at,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,mask_Z_entry]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mask_active_entry,regionJoin_active,regionJoin_active,
      ← regionLoss_of_field J h A τ υ hf,ite_eq_left ⟨rfl,rfl⟩,regionJoin_flip,regionJoin_flip,
      add_self_div_two,regionLoss_join,smul_sub]
    rfl
  · rcases hk with rfl|rfl <;> simp

theorem regionFlow_paired (O : Block (Spin ↥A)) (t : ℝ) (x : Spin ↥(activeSites A)) :
    EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O
      (regionJoin A τ x) (regionJoin A υ x) =
      ∑ y, frozenKernel J h β (activeSites A) τ t x y • O (regionJoin A τ y) (regionJoin A υ y) := by
  let U := Spin ↥(activeSites A)
  let Q := heatQ (frozenProb J h β (activeSites A) τ)
  let D := observableDual (regionSubsystem J h β κ A)
  let f (y : U) := O (regionJoin A τ y) (regionJoin A υ y)
  have hp (n : ℕ) (u : U) : (D^n) O (regionJoin A τ u) (regionJoin A υ u) =
      ∑ y : U, (Q^n) (Pi.single y 1) u • f y := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero,pow_zero]
      change f u = ∑ y : U, (Pi.single y (1:ℝ) : U → ℝ) u • f y
      simp [Pi.single_apply,ite_smul]
    | succ n ih =>
      simp only [pow_succ',mul_apply_eq_comp]
      rw [regionDual_paired J h β κ A τ υ hf hk]
      simp only [ih,← Finset.sum_sub_distrib,Finset.smul_sum,← sub_smul,← mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [frozen_heatQ_apply,Finset.sum_smul]
  have hs := EntryFlow.hasSum D t O (regionJoin A τ x) (regionJoin A υ x)
  simp only [hp,Finset.smul_sum] at hs
  let ev (y : U) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) x).comp
        (ContinuousLinearMap.apply ℝ (U → ℝ) (Pi.single y (1 : ℝ) : U → ℝ))).smulRight (f y)
  have hh := hasSum_sum (s := Finset.univ) (fun y _ => (ev y).hasSum (EntryFlow.exp_terms Q t))
  simp only [map_smul] at hh
  exact hs.unique hh

end
end IsingStability.Stopped

