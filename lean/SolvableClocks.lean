import ClockCharacterization
import Lemma81

/-!
# The two solvable observables are realized by finite site laws

Both directions concern nonnegative observation times. Existence of
the window laws follows by taking g to be the stated exponential.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem siteClock_zero_beta_iff {d : ℕ} (hd : 0 < d) (J h : ℝ) (hJ : 0 ≤ J) (g : ℝ → ℝ) :
    SiteClockInput d J h 0 g ↔ ∀ t : ℝ, 0 ≤ t → g t = Real.exp (-t) := by
  rw [siteClock_iff_limit hd J h 0 hJ le_rfl g]
  exact forall_congr' fun t => forall_congr' fun ht => by rw [uInfinity_zero_beta hd J h hJ t ht]

theorem siteClock_chain_iff (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (g : ℝ → ℝ) :
    SiteClockInput 1 J 0 β g ↔ ∀ t : ℝ, 0 ≤ t →
      g t = Real.exp (-(1-Real.tanh (2*β*J))*t) := by
  rw [siteClock_iff_limit one_pos J 0 β hJ hβ g]
  exact forall_congr' fun t => forall_congr' fun ht => by rw [uInfinity_chain J β hJ hβ t ht]

end
end IsingStability.Stopped

