import RangeStability
import RestrictionTime

/-!
# Corollary 5.3

The mixing hypothesis is on the Hilbert space of each ball, with
its own limiting channel and no external reference system.
Integer radii are sufficient, even if the cutoff is a real number.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def UniformRestrictionMixing (d : ℕ) (J h β κ : ℝ) : Prop :=
  ∃ a q R₀ : ℝ, 0 < a ∧ 0 < q ∧ 0 < R₀ ∧
    ∀ L : ℕ, 3 ≤ L → ∀ (x : TorusSite d L) (R : ℕ), R₀ ≤ R →
      let A := geoBall x R
      LimitTimeBound (regionSubsystem J h β κ A)
        (fun D => strictHalfTime D ≤ a * Real.log (Real.exp 1 * (A.card:ℝ)) ^ q)

theorem admissible_full_radius (d L : ℕ) (R₀ : ℝ) :
    ∃ R : ℕ, R₀ < R ∧ d * (L/2) < R ∧ ∀ x : TorusSite d L, geoBall x R = Finset.univ := by
  let R := max ⌈R₀⌉₊ (d * (L/2)) + 1
  have hR : d * (L/2) < R := Nat.lt_succ_of_le (le_max_right _ _)
  refine ⟨R, (Nat.le_ceil R₀).trans_lt ?_, hR,fun x => geoBall_all_of_diameter x hR.le⟩
  exact_mod_cast (show ⌈R₀⌉₊ < R from Nat.lt_succ_of_le (le_max_left _ _))

/-- This consequence only uses the large balls. In particular, the
proof remains valid for any other restriction convention agreeing on
the full region. -/
theorem full_profile_of_restrictions {d : ℕ} {J h β κ : ℝ}
    (hu : UniformRestrictionMixing d J h β κ) :
    ∃ a q : ℝ, 0 < a ∧ 0 < q ∧ ∀ L : ℕ, 3 ≤ L →
      LimitTimeBound (referenceGen d L J h β κ)
        (fun D => strictHalfTime D ≤ polyTime d L a q) := by
  obtain ⟨a,q,R₀,ha,hq,_,hb⟩ := hu
  refine ⟨a,q,ha,hq,?_⟩
  intro L hL
  obtain ⟨R,hr,_,hf⟩ := admissible_full_radius d L R₀
  let x : TorusSite d L := fun _ => ⟨0,by omega⟩
  have he := hb L hL x R hr.le
  rw [hf x] at he
  simp only [Finset.card_univ, torusSite_card] at he
  exact limitTimeBound_univ d L J h β κ _ he

variable {d : ℕ} (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hu : UniformRestrictionMixing d J h β κ)

include hJ hβ hk hu

theorem polylog_of_uniform_restrictions :
    HasPolyTime d (gibbsHalfTime d J h β κ) := by
  obtain ⟨a,q,ha,hq,hb⟩ := full_profile_of_restrictions hu
  exact ⟨a,q,ha,hq,fun L hL => full_time_of_ball_limit hL J h β κ hJ hβ hk _ (hb L hL)⟩

theorem weighted_stability_of_restrictions (hd : 0 < d) :
    StableForAllBudgets d J h β κ :=
  (polylog_mixing_iff_stable hd J h β κ hJ hβ hk).mp
    (polylog_of_uniform_restrictions J h β κ hJ hβ hk hu)

theorem stability_of_uniform_restrictions (hd : 0 < d) :
    ∀ r ν : ℝ, 0 ≤ r → 0 < ν → RangeStability d J h β κ r ν :=
  range_stability_of_budgets J h β κ
    (weighted_stability_of_restrictions J h β κ hJ hβ hk hu hd)

end
end IsingStability.Stopped
