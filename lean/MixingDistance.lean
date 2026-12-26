import LimitChannel
import TraceNormJordan

/-!
# Distance from a state projection

The supremum uses all density matrices and the unhalved trace norm.
The distance is bounded by two, even for a nonconstant projection.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]
  (S : ℝ → EndBlock U) (X : EndBlock U)

def mixingValues (t : ℝ) : Set ℝ :=
  {r | ∃ ρ, IsState ρ ∧ traceNorm (S t ρ - X ρ) = r}

def mixingDistance (t : ℝ) : ℝ := sSup (mixingValues S X t)

theorem state_distance_le_two (ρ σ : Block U) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (ρ - σ) ≤ 2 := by
  refine (traceNorm_sub_le ρ σ).trans ?_
  rw [traceNorm_state ρ hρ, traceNorm_state σ hσ]
  norm_num

theorem mixing_bdd (hs : StateSemigroup S) (hx : StateProjection S X) (t : ℝ) (ht : 0 ≤ t) :
    ∀ r ∈ mixingValues S X t, r ≤ 2 := by
  rintro _ ⟨ρ, hρ, rfl⟩
  exact state_distance_le_two _ _ (hs.state t ht ρ hρ) (hx.state ρ hρ)

theorem mixing_test (hs : StateSemigroup S) (hx : StateProjection S X) (t : ℝ) (ht : 0 ≤ t)
    (ρ : Block U) (hρ : IsState ρ) : traceNorm (S t ρ - X ρ) ≤ mixingDistance S X t :=
  le_csSup (s := mixingValues S X t) ⟨2, fun r => mixing_bdd S X hs hx t ht r⟩ ⟨ρ,hρ,rfl⟩

variable [Nonempty U]

theorem mixing_le (t C : ℝ)
    (hb : ∀ ρ, IsState ρ → traceNorm (S t ρ - X ρ) ≤ C) :
    mixingDistance S X t ≤ C := by
  obtain ⟨σ,hσ⟩ := state_exists U
  refine csSup_le ⟨_,σ,hσ,rfl⟩ ?_
  rintro _ ⟨ρ,hρ,rfl⟩
  exact hb ρ hρ

theorem mixing_bounds (hs : StateSemigroup S) (hx : StateProjection S X) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ mixingDistance S X t ∧ mixingDistance S X t ≤ 2 := by
  obtain ⟨ρ,hρ⟩ := state_exists U
  exact ⟨(traceNorm_nonneg _).trans (mixing_test S X hs hx t ht ρ hρ),
    mixing_le S X t 2 (fun σ hσ => mixing_bdd S X hs hx t ht _ ⟨σ,hσ,rfl⟩)⟩

def SuccessiveMixing : Prop :=
  AntitoneOn (mixingDistance S X) (Set.Ici 0) ∧
    ∀ t s, 0 ≤ t → 0 ≤ s →
      mixingDistance S X (t+s) ≤ mixingDistance S X t * mixingDistance S X s

end
end IsingStability.Stopped
