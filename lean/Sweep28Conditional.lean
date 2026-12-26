import Sweep28

/-! # Conditional probabilities, a second proof of the B estimate and the constant mode -/
set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section
variable {d L : ℕ} (hd : 1 ≤ d) (hl : 3 ≤ L) (J β : ℝ)

theorem sweep_one (l : List (TorusSite d L)) : sweep J β l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [sweep_cons, P_one, ih]

theorem C_one (l : List (TorusSite d L)) :
    C J β l 1 = (2 / rho d L J β - 1) • (1 : Obs d L) := by
  rw [C, B, sweep_one, sweep_one, sub_smul, one_smul]

include hl

/-- The two Gibbs weights giving the conditional distribution at a site. -/
theorem P_formula (i : TorusSite d L) (f : Obs d L) (x : Spin (TorusSite d L)) :
    P J β i f x =
      (gibbsProb J 0 β x * f x + gibbsProb J 0 β (fullFlip i x) * f (fullFlip i x)) /
        (gibbsProb J 0 β x + gibbsProb J 0 β (fullFlip i x)) := by
  have he := edge_flip hl J β i x
  have ha : torusLoss J 0 i (fullFlip i x) = -torusLoss J 0 i x := by
    rw [torusLoss_eq_energy_diff hl, torusLoss_eq_energy_diff hl, fullFlip_involutive]
    ring
  rw [edge, edge, ha, isingRate_neg] at he
  rw [eq_div_iff (add_pos (gibbsProb_pos _ _ _ _) (gibbsProb_pos _ _ _ _)).ne', P]
  linear_combination (f x - f (fullFlip i x)) * he

theorem P_range (i : TorusSite d L) (f : Obs d L) :
    P J β i f = f ↔ ∀ x y : Spin (TorusSite d L), (∀ k, k ≠ i → x k = y k) → f x = f y := by
  constructor
  · intro hf x y h
    by_cases he : x i = y i
    · have heq : x = y := by
        funext k
        by_cases hk : k = i
        · exact hk.symm ▸ he
        · exact h k hk
      rw [heq]
    have heq : fullFlip i y = x := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [fullFlip, Equiv.coe_fn_mk, Function.update_self]
        exact (Bool.eq_not_of_ne he).symm
      · exact (Function.update_of_ne hk _ _).trans (h k hk).symm
    rw [← hf, ← heq, P_flip hl]
  · intro hf
    funext x
    have he : f (fullFlip i x) = f x := hf _ _ fun k hk => Function.update_of_ne hk _ _
    rw [P, he, sub_self, mul_zero, add_zero]

theorem P_test (i : TorusSite d L) (f g : Obs d L)
    (hg : ∀ x y : Spin (TorusSite d L), (∀ k, k ≠ i → x k = y k) → g x = g y) :
    ip J β (P J β i f) g = ip J β f g := by
  rw [P_symm hl, (P_range hl J β i g).mpr hg]

include hd

/-- This route uses only the forward sweep estimate and Cauchy–Schwarz. -/
theorem B_cauchy {J β : ℝ} {l : List (TorusSite d L)} (hc : Complete l)
    {f : Obs d L} (hf : Centered J β f) :
    ip J β (B J β l f) (B J β l f) ≤ rho d L J β * ip J β f (B J β l f) := by
  have hn := B_positive hl J β l f
  have hp := rho_pos hl d J β
  rcases (ip_nonneg J β (B J β l f)).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg hp.le hn
  apply le_of_mul_le_mul_left _ he
  have hu := ip_cauchy J β (sweep J β l (B J β l f)) (sweep J β l f)
  rw [← B_pair hl J β l (B J β l f) f, ← B_pair hl J β l f f, sq] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (sweep_contraction hd hl hc (B_centered hl l hf)) hn).trans_eq ?_)
  ring

/-- The affine transform strictly increases the norm of the constant 1. -/
theorem C_constant_growth (l : List (TorusSite d L)) :
    ip J β (1 : Obs d L) 1 < ip J β (C J β l 1) (C J β l 1) := by
  have ht : 0 < 4 * (d : ℝ)^2 := by positivity
  have hg : 0 < mswSpectralGap d L (β*J) := (msw_gap_least d hl J β).1.1
  have hr : rho d L J β < 1 :=
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (div_pos hg ht))
  have hs : (1:ℝ) < 2 / rho d L J β - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (rho_pos hl d J β)]
    linarith
  have hu : ip J β (1 : Obs d L) 1 = 1 := by simp [ip, gibbsProb_sum]
  rw [C_one, ip_left_smul, ip_right_smul, hu, mul_one]
  nlinarith

end
end IsingStability.Stopped.Susc.Rate
