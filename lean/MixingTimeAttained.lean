import MixingTime
import MixingDistance
import StationaryFlow

/-!
# Attainment of a finite mixing time

Every fixed state and operator-norm test gives a closed constraint in
time. Their intersection is closed even though there are infinitely
many states and tests. A nonempty set of admissible times therefore
contains its infimum. Evolving the initial state for an extra interval
extends the bound to every later time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem isClosed_traceNorm_le (U : Type) [Fintype U] [DecidableEq U] (δ : ℝ) :
    IsClosed {Y : Block U | traceNorm Y ≤ δ} := by
  have he (Y : Block U) : traceNorm Y ≤ δ ↔
      ∀ A : Block U, ‖A‖ ≤ 1 → ‖matrixTrace U (Y * A)‖ ≤ δ :=
    ⟨fun h A ha => (traceNorm_test Y A ha).trans h, traceNorm_le Y δ⟩
  simp only [he, Set.ofPred_forall]
  refine isClosed_iInter fun A => isClosed_iInter fun _ => ?_
  have hc := (matrixTrace U).toContinuousLinearMap.continuous
  exact isClosed_le (hc.comp (continuous_id'.mul (continuous_const (y := A)))).norm
    continuous_const

variable (D : EndBlock U) (hD : IsGKLS D) (σ : Block U) (hσ : StationaryState D σ) (δ : ℝ)

theorem isClosed_mixing_times :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D t ρ - σ) ≤ δ} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_Ici.inter (isClosed_iInter fun ρ => isClosed_iInter fun _ => ?_)
  exact (isClosed_traceNorm_le U δ).preimage
    ((orbit_continuous D ρ).sub (continuous_const (y := σ)))

theorem mixingTime_attained
    (hne : ∃ s : ℝ, 0 ≤ s ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D s ρ - σ) ≤ δ) :
    0 ≤ mixingTime D σ δ ∧
      ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D (mixingTime D σ δ) ρ - σ) ≤ δ :=
  (isClosed_mixing_times D σ δ).csInf_mem hne ⟨0, fun _ ht => ht.1⟩

include hD in
theorem mixingTime_le_iff
    (hne : ∃ s : ℝ, 0 ≤ s ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D s ρ - σ) ≤ δ)
    (t : ℝ) :
    mixingTime D σ δ ≤ t ↔
      0 ≤ t ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D t ρ - σ) ≤ δ := by
  refine ⟨fun ht => ?_, fun h => (mixingTime_bounds D σ δ t h.1 h.2).2⟩
  obtain ⟨h₀,hb⟩ := mixingTime_attained D σ δ hne
  refine ⟨h₀.trans ht, fun ρ hρ => ?_⟩
  have he := hb _ (state_flow D hD _ (sub_nonneg.mpr ht) ρ hρ)
  rwa [← EntryFlow.add, add_sub_cancel] at he

variable [Nonempty U]
include hD hσ

theorem mixingDistance_le_iff (t : ℝ) (ht : 0 ≤ t) :
    mixingDistance (flowLinear D) (replacement σ) t ≤ δ ↔
      ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D t ρ - σ) ≤ δ := by
  constructor
  · intro hb ρ hρ
    have he := (mixing_test _ _ (gkls_semigroup D hD)
      (gkls_replacement D hD σ hσ) t ht ρ hρ).trans hb
    rwa [flowLinear_apply, replacement_state σ ρ hρ] at he
  · intro h
    refine mixing_le _ _ t δ fun ρ hρ => ?_
    rw [flowLinear_apply, replacement_state σ ρ hρ]
    exact h ρ hρ

theorem mixingTime_eq_sInf :
    mixingTime D σ δ =
      sInf {t : ℝ | 0 ≤ t ∧ mixingDistance (flowLinear D) (replacement σ) t ≤ δ} := by
  unfold mixingTime
  congr 1
  ext t
  exact and_congr_right fun ht => (mixingDistance_le_iff D hD σ hσ δ t ht).symm

theorem mixingDistance_le_of_mixingTime
    (hne : ∃ s : ℝ, 0 ≤ s ∧ mixingDistance (flowLinear D) (replacement σ) s ≤ δ)
    (t : ℝ) (ht : mixingTime D σ δ ≤ t) :
    0 ≤ t ∧ mixingDistance (flowLinear D) (replacement σ) t ≤ δ := by
  obtain ⟨s,hs,hb⟩ := hne
  have he := (mixingTime_le_iff D hD σ δ
    ⟨s, hs, (mixingDistance_le_iff D hD σ hσ δ s hs).mp hb⟩ t).mp ht
  exact ⟨he.1, (mixingDistance_le_iff D hD σ hσ δ t he.1).mpr he.2⟩

end
end IsingStability.Stopped
