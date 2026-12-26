import CoherentUnit
import RegionBasis

/-! # Intertwinement of the equal-field matrix units -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (A : Finset (TorusSite d L)) (τ υ : Spin (TorusSite d L))

def pairedGibbs : Block (Spin ↥A) :=
  pairedEnsemble (frozenGibbs J h β (activeSites A) τ) (regionJoin A τ) (regionJoin A υ)

theorem pairedGibbs_sum :
    pairedGibbs J h β A τ υ =
      ∑ x, frozenGibbs J h β (activeSites A) τ x •
        Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1 := rfl

variable (hf : frozenField (activeSites A) τ = frozenField (activeSites A) υ)
include hf

theorem regionLoss_of_field (i : ↥(activeSites A)) (x : Spin ↥(activeSites A)) :
    regionLoss J h A i (regionJoin A τ x) = regionLoss J h A i (regionJoin A υ x) := by
  rw [regionLoss_join,regionLoss_join,torusLoss,torusLoss,frozen_graphField_eq J h _ τ υ hf,
      supportPatch_pos _ _ _ _ i.property,supportPatch_pos _ _ _ _ i.property]

theorem active_paired_unit (i : ↥(activeSites A)) (x : Spin ↥(activeSites A)) :
    activeGenerator J h β A i (Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1) =
      frozenRate J h β (activeSites A) τ i x •
        (Matrix.single (regionJoin A τ (fullFlip i x)) (regionJoin A υ (fullFlip i x)) 1 -
         Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1) := by
  have hs : regionJoin A τ x (activeIndex A i) = regionJoin A υ x (activeIndex A i) := by
    rw [regionJoin_active,regionJoin_active]
  rw [activeGenerator,matched_site_unit _ (fullFlip_involutive _) _ _ _ _ _ hs
    (regionLoss_of_field J h A τ υ hf i x),regionJoin_flip,regionJoin_flip,regionLoss_join]
  rfl

theorem subsystem_paired_unit (x : Spin ↥(activeSites A)) :
    regionSubsystem J h β 0 A (Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1) =
      ∑ i, frozenRate J h β (activeSites A) τ i x •
        (Matrix.single (regionJoin A τ (fullFlip i x)) (regionJoin A υ (fullFlip i x)) 1 -
         Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1) := by
  simp only [regionSubsystem,zero_smul,add_zero,sum_at,active_paired_unit J h β A τ υ hf]

theorem pairedGibbs_stationary (hl : 3 ≤ L) :
    regionSubsystem J h β 0 A (pairedGibbs J h β A τ υ) = 0 := by
  rw [regionSubsystem, zero_smul,add_zero,sum_at]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [pairedGibbs_sum,map_sum,map_smul,active_paired_unit J h β A τ υ hf,
    smul_smul,smul_sub,Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_
  have hs := (fullFlip i).sum_comp (fun x =>
    (frozenGibbs J h β (activeSites A) τ x * frozenRate J h β (activeSites A) τ i x) •
    Matrix.single (regionJoin A τ x) (regionJoin A υ x) (1:ℂ))
  exact (Finset.sum_congr rfl fun x _ => by rw [frozenRate_balance J h β _ τ hl i x]).trans hs

theorem pairedGibbs_flow (hl : 3 ≤ L) (t : ℝ) :
    EntryFlow.flow (regionSubsystem J h β 0 A) t (pairedGibbs J h β A τ υ) =
      pairedGibbs J h β A τ υ :=
  fixed_of_generator_zero _ _ (pairedGibbs_stationary J h β A τ υ hf hl) t

end
end IsingStability.Stopped
