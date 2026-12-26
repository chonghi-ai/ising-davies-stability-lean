import RangeWeight
import Theorem52

/-!
# Fixed-range form of weighted stability

Use one weighted budget for every volume and every family having
the prescribed range and per-site strength. The threshold, rate,
and prefactor remain unchanged by the conversion.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def RangeStability (d : ℕ) (J h β κ r ν : ℝ) : Prop :=
  ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
      (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
      (∀ a, IsGKLS (K a)) → RangeBound P r → StrengthBound P (perturbWeight P K) ν →
        ExponentialMixing (familyGen J h β κ ε P K Finset.univ) (8 * ((L^d : ℕ) : ℝ)) c

variable {d : ℕ}

theorem range_stability_of_uniform (J h β κ r ν : ℝ) (hr : 0 ≤ r)
    (hs : UniformStability d J h β κ ((2*r+1)^d * ν)) :
    RangeStability d J h β κ r ν := by
  obtain ⟨ε₀,c,he,hc,hu⟩ := hs
  refine ⟨ε₀,c,he,hc,?_⟩
  intro L hL ε hε hε₀ A inst P K dec hK hP hν
  exact hu L hL ε hε hε₀ A P K hK (perturb_weight_of_range P K r ν hr hP hν)

theorem range_stability_of_budgets (J h β κ : ℝ)
    (hs : StableForAllBudgets d J h β κ) (r ν : ℝ) (hr : 0 ≤ r) (hν : 0 < ν) :
    RangeStability d J h β κ r ν :=
  range_stability_of_uniform J h β κ r ν hr (hs _ (by positivity))

end
end IsingStability.Stopped
