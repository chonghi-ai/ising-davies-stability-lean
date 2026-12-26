import StateDefs
import FlowTestDual
import CutVolterra
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# State semigroups, limits and invariant replacements

Only the action on density matrices is required to express absorption.
Pointwise convergence on those matrices suffices, including when the
limit retains more than one stationary state. For an invariant replacement
the same identities hold even without convergence.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {U : Type} [Fintype U]

structure StateSemigroup (S : ℝ → EndBlock U) : Prop where
  zero : ∀ ρ, S 0 ρ = ρ
  add : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ ρ, S (t+s) ρ = S t (S s ρ)
  state : ∀ t, 0 ≤ t → ∀ ρ, IsState ρ → IsState (S t ρ)

structure StateProjection (S : ℝ → EndBlock U) (X : EndBlock U) : Prop where
  state : ∀ ρ, IsState ρ → IsState (X ρ)
  left : ∀ t, 0 ≤ t → ∀ ρ, IsState ρ → S t (X ρ) = X ρ
  right : ∀ t, 0 ≤ t → ∀ ρ, IsState ρ → X (S t ρ) = X ρ
  idem : ∀ ρ, IsState ρ → X (X ρ) = X ρ

def replacement (σ : Block U) : EndBlock U := (matrixTrace U).smulRight σ

theorem replacement_apply (σ Y : Block U) :
    replacement σ Y = matrixTrace U Y • σ := rfl

theorem replacement_state (σ ρ : Block U) (hρ : IsState ρ) : replacement σ ρ = σ := by
  rw [replacement_apply, hρ.2, one_smul]

theorem projection_of_invariant (S : ℝ → EndBlock U) (hs : StateSemigroup S)
    (σ : Block U) (hσ : IsState σ) (hi : ∀ t, 0 ≤ t → S t σ = σ) :
    StateProjection S (replacement σ) where
  state ρ hρ := by rw [replacement_state σ ρ hρ]; exact hσ
  left t ht ρ hρ := by rw [replacement_state σ ρ hρ]; exact hi t ht
  right t ht ρ hρ := by rw [replacement_state σ _ (hs.state t ht ρ hρ), replacement_state σ ρ hρ]
  idem ρ hρ := by rw [replacement_state σ ρ hρ, replacement_state σ σ hσ]


theorem projection_of_limit [DecidableEq U] (S : ℝ → EndBlock U) (hs : StateSemigroup S) (X : EndBlock U)
    (hlim : ∀ ρ, IsState ρ → Tendsto (fun t => S t ρ) atTop (𝓝 (X ρ))) :
    StateProjection S X := by
  have hp (ρ) (hρ : IsState ρ) : IsState (X ρ) := by
    apply (isClosed_state U).mem_of_tendsto (hlim ρ hρ)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hs.state t ht ρ hρ
  have hshift (t : ℝ) (ht : 0 ≤ t) (ρ) (hρ : IsState ρ) :
      Tendsto (fun s => S (t+s) ρ) atTop (𝓝 (X ρ)) :=
    (hlim ρ hρ).comp (tendsto_atTop_mono (fun s => le_add_of_nonneg_left ht) tendsto_id)
  have hl (t : ℝ) (ht : 0 ≤ t) (ρ) (hρ : IsState ρ) : S t (X ρ) = X ρ := by
    refine tendsto_nhds_unique (((S t).continuous_of_finiteDimensional.tendsto _).comp
      (hlim ρ hρ)) ((hshift t ht ρ hρ).congr' ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hst
    exact hs.add t s ht hst ρ
  refine ⟨hp,hl,?_,?_⟩
  · intro t ht ρ hρ
    refine tendsto_nhds_unique (hlim _ (hs.state t ht ρ hρ)) ((hshift t ht ρ hρ).congr' ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hst
    exact (congrArg (fun u => S u ρ) (add_comm t s)).trans (hs.add s t hst ht ρ)
  · intro ρ hρ
    refine tendsto_nhds_unique (hlim _ (hp ρ hρ)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hl t ht ρ hρ).symm

theorem gkls_semigroup (D : EndBlock U) (hD : IsGKLS D) : StateSemigroup (flowLinear D) where
  zero := entryFlow_at_zero D
  add t s _ _ := EntryFlow.add D t s
  state t ht ρ hρ := state_flow D hD t ht ρ hρ

theorem gkls_replacement (D : EndBlock U) (hD : IsGKLS D) (σ : Block U)
    (hσ : StationaryState D σ) : StateProjection (flowLinear D) (replacement σ) :=
  projection_of_invariant _ (gkls_semigroup D hD) σ hσ.1 hσ.2

end
end IsingStability.Stopped
