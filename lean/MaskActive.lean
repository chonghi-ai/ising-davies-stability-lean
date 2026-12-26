import MaskComm

/-! # Removing one transverse term on masks that exclude its gain -/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

open scoped Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

def regionalDamping (i : ↥(activeSites A)) (σ : Spin ↥A) :=
  (isingRate β (regionLoss J h A i σ) - rateFloor d J h β) / 2

theorem masked_gain_zero (i : ↥(activeSites A)) (p : Spin ↥A → Spin ↥A → Prop)
    (hp : MaskStable A p)
    (hn : ∀ σ τ, p σ τ →
      ¬ (σ (activeIndex A i) = τ (activeIndex A i) ∧ regionLoss J h A i σ = regionLoss J h A i τ))
    (Y : Block (Spin ↥A)) :
    let H := Matrix.diagonal (fun σ => (regionalDamping J h β A i σ : ℂ))
    observableDual (activeGenerator J h β A i) (pairMask p Y) =
      -(H * pairMask p Y + pairMask p Y * H) - rateFloor d J h β • pairMask p Y := by
  intro H
  ext σ τ
  rw [mask_active_entry, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  by_cases hs : p σ τ
  · rw [ite_eq_right (hn σ τ hs)]
    simp only [regionalDamping,Complex.real_smul,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  · simp [pairMask_apply,hp i σ τ,hs]

theorem mask_active_decay (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (i : ↥(activeSites A)) (p : Spin ↥A → Spin ↥A → Prop) (hp : MaskStable A p)
    (hn : ∀ σ τ, p σ τ →
      ¬ (σ (activeIndex A i) = τ (activeIndex A i) ∧ regionLoss J h A i σ = regionLoss J h A i τ))
    (O : Block (Spin ↥A)) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairMask p (EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O)‖ ≤
      Real.exp (-rateFloor d J h β*t) * ‖pairMask p O‖ := by
  let M := (∑ j ∈ Finset.univ.erase i, activeGenerator J h β A j) +
    κ • ∑ k : ↥A, dissipator (pauliZ (fun σ : Spin ↥A => σ k))
  have hM : IsGKLS M := .add (.sum _ _ fun j _ => activeGenerator_gkls J h β A j)
    (.scale hk (.sum _ _ fun _ _ => .jump _))
  have he : regionSubsystem J h β κ A = M + activeGenerator J h β A i := by
    unfold regionSubsystem M
    rw [add_right_comm _ _ (activeGenerator J h β A i), Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  refine mask_damped_decay _ _ M hM (regionalDamping J h β A i)
    (fun σ => siteDamping_nonneg J h β hL hJ hb i.val (regionExtend A σ)) _ ?_ O t ht
  intro Y
  rw [mask_region_comm _ _ _ _ _ _ hp,he,dual_add,LinearMap.add_apply,
    masked_gain_zero _ _ _ _ _ _ hp hn]
  abel

end
end IsingStability.Stopped

