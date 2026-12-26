import Mathlib.Basic.Real.Basic

/-!
# Uniform parameters across a finite range and a tail

At each step lower the cutoff by one, keeping the smaller of the two
amplitude thresholds and the smaller decay rate at a fixed prefactor.
No monotonicity in the perturbation amplitude or the size is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped

theorem uniform_of_small_large (P : ℕ → ℝ → ℝ → Prop) (K : ℕ)
    (hmono : ∀ L, 3 ≤ L → ∀ ε, 0 ≤ ε → ∀ c c',
      c' ≤ c → P L ε c → P L ε c')
    (hsmall : ∀ L, 3 ≤ L → L < K → ∃ ε₀ c,
      0 < ε₀ ∧ 0 < c ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → P L ε c)
    (hlarge : ∃ ε₀ c, 0 < ε₀ ∧ 0 < c ∧
      ∀ L, 3 ≤ L → K ≤ L → ∀ ε, 0 ≤ ε → ε ≤ ε₀ → P L ε c) :
    ∃ ε₀ c, 0 < ε₀ ∧ 0 < c ∧
      ∀ L, 3 ≤ L → ∀ ε, 0 ≤ ε → ε ≤ ε₀ → P L ε c := by
  induction K with
  | zero =>
    obtain ⟨a, r, ha, hr, h⟩ := hlarge
    exact ⟨a, r, ha, hr, fun L hL => h L hL (Nat.zero_le L)⟩
  | succ K ih =>
    refine ih (fun L hL h => hsmall L hL (Nat.lt_succ_of_lt h)) ?_
    obtain ⟨a, r, ha, hr, h⟩ := hlarge
    by_cases hK : 3 ≤ K
    · obtain ⟨b, s, hb, hs, g⟩ := hsmall K hK (Nat.lt_succ_self K)
      have hrs : 0 < min r s := lt_min hr hs
      refine ⟨min a b, min r s, lt_min ha hb, hrs, ?_⟩
      intro L hL hKL ε hε he
      rcases hKL.eq_or_lt with rfl | hlt
      · exact hmono _ hL ε hε _ _ (min_le_right _ _)
          (g ε hε (he.trans (min_le_right _ _)))
      · exact hmono _ hL ε hε _ _ (min_le_left _ _)
          (h L hL hlt ε hε (he.trans (min_le_left _ _)))
    · exact ⟨a, r, ha, hr, fun L hL _ => h L hL ((lt_of_not_ge hK).trans_le hL)⟩

end IsingStability.Stopped
