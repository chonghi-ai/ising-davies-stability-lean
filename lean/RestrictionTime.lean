import BallGeneratorMixing
import Theorem52

/-!
# From the strict mixing time to the closed half-time

Use the conventions of Montañà-López et al., Definitions 2.1 and 2.4
(arXiv:2609.36016v1). Only the action of the pointwise limit on
states enters. We prove nonemptiness on the full torus before comparing
infima. The strict threshold need not hold at the infimum.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

def strictHalfTime (D : ℝ → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ D t < 1/2}

theorem closed_time_le_strict (D : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hl : Tendsto D atTop (𝓝 0)) :
    sInf {t : ℝ | 0 ≤ t ∧ D t ≤ δ} ≤ sInf {t : ℝ | 0 < t ∧ D t < δ} := by
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hl.eventually (gt_mem_nhds hδ))).exists
  exact csInf_le_csInf ⟨0, fun _ h => h.1⟩ ⟨t,ht,he⟩ fun _ h => ⟨h.1.le,h.2.le⟩

variable {d L : ℕ} (hL : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hL hJ hβ hk

theorem full_limit_is_gibbs (X : EndBlock (Spin (TorusSite d L)))
    (hl : ∀ ρ, IsState ρ → Tendsto (fun t => flowLinear (referenceGen d L J h β κ) t ρ)
      atTop (𝓝 (X ρ))) (ρ) (hρ : IsState ρ) : X ρ = torusGibbs d L J h β := by
  have hp := projection_of_limit _ (gkls_semigroup _ (zero_gen_gkls J h β κ hk)) X hl
  exact (gibbs_convergence hL J h β κ hJ hβ hk).2.1 _
    ⟨hp.state ρ hρ,fun t ht => hp.left t ht ρ hρ⟩

theorem full_limit_distance (X : EndBlock (Spin (TorusSite d L)))
    (hl : ∀ ρ, IsState ρ → Tendsto (fun t => flowLinear (referenceGen d L J h β κ) t ρ)
      atTop (𝓝 (X ρ))) :
    mixingDistance (flowLinear (referenceGen d L J h β κ)) X = gibbsDistance d L J h β κ := by
  funext t
  apply congrArg sSup
  ext r
  constructor <;> rintro ⟨ρ,hρ,hr⟩ <;> refine ⟨ρ,hρ,?_⟩
  · rwa [replacement_state _ ρ hρ, ← full_limit_is_gibbs hL J h β κ hJ hβ hk X hl ρ hρ]
  · rwa [full_limit_is_gibbs hL J h β κ hJ hβ hk X hl ρ hρ, ← replacement_state (torusGibbs d L J h β) ρ hρ]

theorem full_closed_le_strict :
    gibbsHalfTime d J h β κ L ≤ strictHalfTime (gibbsDistance d L J h β κ) := by
  unfold gibbsHalfTime
  rw [mixingTime_eq_sInf _ (zero_gen_gkls J h β κ hk) _ (gibbs_stationary hL J h β κ hk)]
  exact closed_time_le_strict _ _ (by norm_num) (gibbs_convergence hL J h β κ hJ hβ hk).2.2

theorem full_time_of_ball_limit (T : ℝ)
    (hu : LimitTimeBound (referenceGen d L J h β κ) (fun D => strictHalfTime D ≤ T)) :
    gibbsHalfTime d J h β κ L ≤ T := by
  obtain ⟨X,hl,ht⟩ := hu
  rw [full_limit_distance hL J h β κ hJ hβ hk X hl] at ht
  exact (full_closed_le_strict hL J h β κ hJ hβ hk).trans ht

end
end IsingStability.Stopped

