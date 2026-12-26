import Corollary73

/-! # From the frozen ball criterion to weighted stability

Agreement of candidate limiting maps on states suffices to identify the distance.
The real radius cutoff is retained while only integer radii are quantified.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

def ballClass (d : ℕ) (R₀ : ℝ) : RegionClass d :=
  fun L A => ∃ (x : TorusSite d L) (R : ℕ), R₀ ≤ R ∧ A = geoBall x R

variable {d L : ℕ} (J h β κ : ℝ) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

theorem regionLog_ball (x : TorusSite d L) (R : ℕ) :
    regionLog (geoBall x R).card = Real.log (Real.exp 1 * ((geoBall x R).card : ℝ)) := by
  apply regionLog_of_pos
  apply Finset.card_pos.mpr
  exact ⟨x, (mem_geoBall x x R).mpr ((torusDepth_self x).le.trans (Nat.zero_le R))⟩

include hJ hb hk

theorem limitTimeBound_iff_regionD (A : Finset (TorusSite d L)) (hl : 3 ≤ L)
    (P : (ℝ → ℝ) → Prop) :
    LimitTimeBound (regionSubsystem J h β κ A) P ↔ P (regionD J h β κ A) := by
  constructor
  · rintro ⟨X,hX,hP⟩
    have he (ρ) (hρ : IsState ρ) : X ρ = restrictionLimit J h β κ A ρ :=
      tendsto_nhds_unique (hX ρ hρ) (restriction_limit J h β κ A hl hJ hb hk ρ)
    have hd : mixingDistance (flowLinear (regionSubsystem J h β κ A)) X =
        regionD J h β κ A := by
      funext t
      apply congrArg sSup
      ext r
      constructor
      · rintro ⟨ρ,hρ,rfl⟩
        exact ⟨ρ,hρ,by rw [he ρ hρ]⟩
      rintro ⟨ρ,hρ,rfl⟩
      exact ⟨ρ,hρ,by rw [he ρ hρ]⟩
    rwa [hd] at hP
  exact fun hP => ⟨restrictionLimit J h β κ A,
    fun ρ _ => restriction_limit J h β κ A hl hJ hb hk ρ,hP⟩

theorem uniform_restrictions_iff_frozen :
    UniformRestrictionMixing d J h β κ ↔
      ∃ R₀ : ℝ, 0 < R₀ ∧ FrozenPoly (ballClass d R₀) J h β := by
  constructor
  · rintro ⟨a,q,R₀,ha,hq,hR,hU⟩
    refine ⟨R₀,hR,(corollary_73_strict _ J h β κ hJ hb hk).mp ⟨a,q,ha,hq,?_⟩⟩
    rintro L hl A ⟨x,R,hr,rfl⟩
    rw [regionLog_ball]
    exact (limitTimeBound_iff_regionD J h β κ hJ hb hk _ hl _).mp (hU L hl x R hr)
  rintro ⟨R₀,hR,hF⟩
  obtain ⟨a,q,ha,hq,hU⟩ := (corollary_73_strict _ J h β κ hJ hb hk).mpr hF
  refine ⟨a,q,R₀,ha,hq,hR,fun L hl x R hr => ?_⟩
  have hT := hU L hl (geoBall x R) ⟨x,R,hr,rfl⟩
  rw [regionLog_ball] at hT
  exact (limitTimeBound_iff_regionD J h β κ hJ hb hk _ hl _).mpr hT

theorem weighted_stability_of_frozen_balls (hd : 0 < d) {R₀ : ℝ} (hR : 0 < R₀)
    (hF : FrozenPoly (ballClass d R₀) J h β) :
    StableForAllBudgets d J h β κ :=
  weighted_stability_of_restrictions J h β κ hJ.le hb hk
    ((uniform_restrictions_iff_frozen J h β κ hJ hb hk).mpr ⟨R₀,hR,hF⟩) hd

end
end IsingStability.Stopped
