import MaskNorm
import MaskDamping

/-! # Commuting masks for the genuine regional generator -/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

open scoped Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

theorem mask_Z_entry (k : ↥A) (O : Block (Spin ↥A)) (σ τ : Spin ↥A) :
    observableDual (dissipator (pauliZ (fun x : Spin ↥A => x k))) O σ τ =
      -((if σ k = τ k then 0 else 2 : ℝ) • O σ τ) := by
  let Z := pauliZ (fun x : Spin ↥A => x k)
  rw [observableDual_apply,dissipator_Z,Matrix.sub_mul,map_sub,matrixTrace_single_mul]
  change matrixTrace _ (Z * Matrix.single τ σ 1 * Z * O) - _ = _
  rw [Matrix.mul_assoc Z,Matrix.mul_assoc Z,matrixTrace_mul_comm Z,Matrix.mul_assoc,
    Matrix.mul_assoc,matrixTrace_single_mul]
  simpa only [one_smul,mul_one,Matrix.sub_apply,Matrix.mul_assoc] using
    pauliZ_term (fun x : Spin ↥A => x k) 1 O σ τ

theorem mask_active_entry (i : ↥(activeSites A)) (O : Block (Spin ↥A)) (σ τ : Spin ↥A) :
    observableDual (activeGenerator J h β A i) O σ τ =
      (if σ (activeIndex A i) = τ (activeIndex A i) ∧ regionLoss J h A i σ = regionLoss J h A i τ then
        isingRate β (regionLoss J h A i σ) • O (fullFlip (activeIndex A i) σ)
          (fullFlip (activeIndex A i) τ) else 0) -
      ((isingRate β (regionLoss J h A i σ) + isingRate β (regionLoss J h A i τ)) / 2) • O σ τ := by
  rw [activeGenerator,observableDual_site _ _ _ _ _ (fullFlip_involutive _)
    (fun _ => Function.update_self _ _ _),heisenbergSite_apply _ _ _ _ _ (fullFlip_involutive _)
    (fun _ => Function.update_self _ _ _)]
  simp

def MaskStable (p : Spin ↥A → Spin ↥A → Prop) :=
  ∀ (i : ↥(activeSites A)) (σ τ : Spin ↥A),
    p (fullFlip (activeIndex A i) σ) (fullFlip (activeIndex A i) τ) ↔ p σ τ

theorem mask_region_comm (p : Spin ↥A → Spin ↥A → Prop) (hp : MaskStable A p)
    (O : Block (Spin ↥A)) :
    pairMask p (observableDual (regionSubsystem J h β κ A) O) =
      observableDual (regionSubsystem J h β κ A) (pairMask p O) := by
  simp only [regionSubsystem,dual_add,dual_smul,dual_sum,LinearMap.add_apply,
    LinearMap.smul_apply,sum_at,map_add,map_smul,map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (congrArg (κ • ·) (Finset.sum_congr rfl fun k _ => ?_))
  · ext σ τ
    by_cases hs : p σ τ <;> simp [pairMask_apply,mask_active_entry,hp i σ τ,hs]
  · ext σ τ
    by_cases hs : p σ τ <;> simp [pairMask_apply,mask_Z_entry,hs]

end
end IsingStability.Stopped

