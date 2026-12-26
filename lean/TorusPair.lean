import ClockGap
import ThermoLimit

/-!
# Coupling two tori on a common grid

Inside the shared chart use the second torus's clocks. Elsewhere
the first torus has its own clocks. The chart matches local fields at
depth R itself and is injective through depth R+1.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

def matchedClock {A B : Type} (φ : A → B) (depth : A → ℕ) (R : ℕ)
    (hi : Set.InjOn φ {x | depth x ≤ R}) : A ↪ A ⊕ B where
  toFun x := if depth x ≤ R then Sum.inr (φ x) else Sum.inl x
  inj' := by
    intro x y h
    dsimp only at h
    split at h <;> split at h
    · exact hi (by assumption) (by assumption) (Sum.inr.inj h)
    · contradiction
    · contradiction
    · exact Sum.inl.inj h

variable {d b c : ℕ}

theorem comparison_prob_of_local (j x : TorusSite d b) (R : ℕ)
    (hb : 2*R+3 ≤ b) (hc : 2*R+3 ≤ c) (hx : torusDepth j x ≤ R)
    (J h β : ℝ) (σ : Spin (TorusSite d b)) (τ : Spin (TorusSite d c))
    (ha : ∀ y ∈ torusNbr x, σ y = τ (comparisonSite (by omega) j y)) :
    torusProb J h β x σ = torusProb J h β (comparisonSite (by omega) j x) τ := by
  unfold torusProb
  rw [comparisonSite_field j x R hb hc hx J h τ]
  unfold graphField
  have hs : (∑ y ∈ torusNbr x, spinSign (σ y)) =
      ∑ y ∈ torusNbr x, spinSign ((τ ∘ comparisonSite (by omega) j) y) :=
    Finset.sum_congr rfl fun y hy => congrArg spinSign (ha y hy)
  rw [hs]

variable (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd hJ hβ

theorem pair_clock_bound (t : ℝ) (ht : 0 ≤ t) (R k : ℕ) (hk : 1 ≤ k) (hkR : k ≤ R+1)
    (hb : 2*R+3 ≤ b) (hc : 2*R+3 ≤ c) :
    |uTorus d b (by omega) J h β t - uTorus d c (by omega) J h β t| ≤
      speedTerm d k t / (↑(2*d) : ℝ) := by
  let A := TorusSite d b
  let B := TorusSite d c
  let j : A := fun _ => ⟨0,by omega⟩
  let φ : A → B := comparisonSite (by omega) j
  let p : A → Spin A → ℝ := torusProb J h β
  let q : B → Spin B → ℝ := torusProb J h β
  let s := heatThresholds p ∪ heatThresholds q
  have hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h'|h'
    · exact heatThresholds_bounds p (torusProb_mem J h β) _ h'
    · exact heatThresholds_bounds q (torusProb_mem J h β) _ h'
  have h1 : 1 ∈ s := Finset.mem_union_left _ (heatThresholds_one _)
  let e := matchedClock φ (torusDepth j) (R+1) (comparisonSite_injOn j hc)
  let f : B ↪ A ⊕ B := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  rw [uTorus_eq _ J h β t j, uTorus_eq _ J h β t (φ j)]
  refine heatGap_compare e f s p q φ hs h1
    (fun i σ => Finset.mem_union_left _ (heatThresholds_mem p i σ))
    (fun i τ => Finset.mem_union_right _ (heatThresholds_mem q i τ))
    (torusProb_mono J h β hJ hβ) (torusProb_mono J h β hJ hβ)
    torusNbr (torusDepth j) d k hd hk (fun x => (torusNbr_card (by omega) x).le)
    (torusDepth_step j) ?_ ?_ j (torusDepth_self j) t ht
  · intro x hx
    exact ite_eq_left (by omega : torusDepth j x ≤ R+1)
  · intro x hx
    exact comparison_prob_of_local j x R hb hc (by omega) J h β

theorem torus_pair_comparison : PairComparison d J h β := by
  intro t ht R hR b c hb hc
  refine (pair_clock_bound hd J h β hJ hβ t ht R R hR (by omega) hb hc).trans ?_
  have hD : (1:ℝ) ≤ ↑(2*d : ℕ) := by exact_mod_cast (show 1 ≤ 2*d by omega)
  simpa only [speedTerm, Nat.cast_mul, Nat.cast_ofNat] using
    div_le_self (speedTerm_nonneg d R t ht) hD

theorem pair_clock_extra (t : ℝ) (ht : 0 ≤ t) (R : ℕ)
    (hb : 2*R+3 ≤ b) (hc : 2*R+3 ≤ c) :
    |uTorus d b (by omega) J h β t - uTorus d c (by omega) J h β t| ≤
      speedTerm d (R+1) t / (↑(2*d) : ℝ) :=
  pair_clock_bound hd J h β hJ hβ t ht R (R+1) (by omega) le_rfl hb hc

end
end IsingStability.Stopped

