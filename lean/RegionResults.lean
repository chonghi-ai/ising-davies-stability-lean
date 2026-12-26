import RegionConvergence
import MaskBounds
import MaskTelescope

/-! # Propositions 7.1 and 7.2(a,b) for the balanced regional generator -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

def fieldLabel (σ : Spin ↥A) := (regionInside A σ, regionField A σ)

theorem fieldLabel_match : SectorMatch 0 A (fieldLabel A) := by
  intro σ τ he
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he, .inl rfl⟩

theorem spinLabel_match : SectorMatch κ A id := by
  intro σ τ he
  change σ = τ at he
  subst τ
  exact ⟨rfl,rfl,.inr rfl⟩

theorem proposition_71 (hl : 3 ≤ L) (hk : 0 < κ) :
    RegionMixing J h β κ A id A.card (2 * κ) := by
  apply regionMixing_of_mask J h β κ A id hl hk.le (spinLabel_match κ A) _ _ (by positivity)
  intro O hO t ht
  exact region_spin_telescope A _ _ (fun k => spinMask_decay J h β κ A hk.le k O hO t ht)

theorem proposition_71_v2 (hl : 3 ≤ L) (hk : 0 < κ) (t : ℝ) (ht : 0 ≤ t) :
    2 * frozenWorst J h β A t ≤
      mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t ∧
    mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t ≤
      2 * A.card * Real.exp (-(2*κ)*t) + 2 * frozenWorst J h β A t := by
  obtain ⟨hlo,hup⟩ := (proposition_71 J h β κ A hl hk).distance t ht
  exact ⟨hlo,hup.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by linarith [(Nat.cast_nonneg (α := ℝ) A.card)]) (Real.exp_pos _).le) _)⟩

theorem proposition_72 (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) :
    RegionMixing J h β 0 A (fieldLabel A) (3 * (activeSites A).card) (rateFloor d J h β) := by
  apply regionMixing_of_mask J h β 0 A _ hl le_rfl (fieldLabel_match A) _ _ (rateFloor_pos _ _ _ _)
  intro O hO t ht
  dsimp only
  have he : (fun σ τ => fieldLabel A σ = fieldLabel A τ) =
      (fun σ τ => regionInside A σ = regionInside A τ ∧ regionField A σ = regionField A τ) := by
    funext σ τ
    simp [fieldLabel]
  rw [he]
  exact region_field_telescope A _ _
    (fun i => activeMask_decay J h β 0 A hl hJ.le hb le_rfl i O hO t ht)
    (fun i => fieldMask_decay J h β 0 A hl hJ hb le_rfl i O hO t ht)

end
end IsingStability.Stopped

