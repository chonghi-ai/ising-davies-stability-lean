import IterateStates

/-!
# Explicit time to a prescribed accuracy

The integer stopping criterion uses the full trace norm and the floor
estimate directly. Its ceiling formula never rounds up the continuous
envelope first. Both bounds are uniform over the initial states.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- Time when every state is within δ of the reference state. The real-valued
infimum is used for nonempty sets of admissible times. -/
def mixingTime {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U) (σ : Block U) (δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D t ρ - σ) ≤ δ}

theorem mixingTime_bounds {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U)
    (σ : Block U) (δ t : ℝ) (ht : 0 ≤ t)
    (h : ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D t ρ - σ) ≤ δ) :
    0 ≤ mixingTime D σ δ ∧ mixingTime D σ δ ≤ t :=
  ⟨le_csInf ⟨t, ht, h⟩ (fun _ hb => hb.1), csInf_le ⟨0, fun _ hb => hb.1⟩ ⟨ht, h⟩⟩

theorem ceil_log_target (C : ℝ) (hC : 0 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    C ≤ δ * 2^⌈Real.log (C / δ) / Real.log 2⌉₊ := by
  rcases hC.eq_or_lt with he | hc
  · rw [← he]
    positivity
  have hlog := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    (Nat.le_ceil (Real.log (C / δ) / Real.log 2))
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hc hδ), Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    at he
  exact (div_le_iff₀' hδ).mp he

variable {d L : ℕ} (D : EndBlock (Spin (TorusSite d L))) (hD : IsGKLS D)
  (T : ℝ) (hT : 0 < T)
  (half : ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
    totalQ (EntryFlow.flow (observableDual D) T O) ≤ (1/2) * totalQ O)

include hD hT half

/-- Exact integer-block stopping criterion, with one factor of two saved
compared to rounding an exponential envelope. -/
theorem pair_mixing_after_steps (n : ℕ) (t : ℝ) (ht : (n : ℝ) * T ≤ t)
    (δ : ℝ) (hδ : 4 * ((L^d : ℕ) : ℝ) ≤ δ * 2^n)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤ δ := by
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  refine (pair_mixing_floor D hD T hT half t ht' ρ σ hρ hσ).trans ?_
  have hn := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hn)
    (by positivity : (0 : ℝ) ≤ 4 * ((L^d : ℕ) : ℝ))).trans ?_
  rw [one_div_pow, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ (by positivity)).mpr hδ

/-- An explicit real-valued stopping time for the unhalved trace norm. -/
theorem pair_mixing_after_log (t : ℝ) (ht : 0 ≤ t) (δ : ℝ) (hδ : 0 < δ)
    (hstop : T * Real.log (8 * ((L^d : ℕ) : ℝ) / δ) / Real.log 2 ≤ t)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤ δ := by
  refine (pair_mixing D hD T hT half t ht ρ σ hρ hσ).trans ?_
  set C := 8 * ((L^d : ℕ) : ℝ)
  have hC : 0 ≤ C := by positivity
  rcases hC.eq_or_lt with he | hc
  · rw [← he, zero_mul]
    exact hδ.le
  rw [mul_comm T, ← div_div_eq_mul_div] at hstop
  have hlog := (div_le_iff₀' (div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hT)).mp hstop
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  refine (div_le_iff₀' (Real.exp_pos _)).mpr ((div_le_iff₀ hδ).mp ?_)
  exact (Real.exp_log (div_pos hc hδ)).symm.le.trans (Real.exp_le_exp.mpr hlog)

theorem pair_mixing_after_ceil (t : ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ht : (⌈Real.log (4 * ((L^d : ℕ) : ℝ) / δ) / Real.log 2⌉₊ : ℝ) * T ≤ t)
    (ρ σ : Block (Spin (TorusSite d L))) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow D t ρ - EntryFlow.flow D t σ) ≤ δ :=
  pair_mixing_after_steps D hD T hT half _ t ht δ
    (ceil_log_target _ (by positivity) δ hδ) ρ σ hρ hσ

theorem mixingTime_le_ceil (σ : Block (Spin (TorusSite d L))) (hσ : StationaryState D σ)
    (δ : ℝ) (hδ : 0 < δ) :
    mixingTime D σ δ ≤ (⌈Real.log (4 * ((L^d : ℕ) : ℝ) / δ) / Real.log 2⌉₊ : ℝ) * T := by
  let t := (⌈Real.log (4 * ((L^d : ℕ) : ℝ) / δ) / Real.log 2⌉₊ : ℝ) * T
  have ht : 0 ≤ t := by positivity
  refine (mixingTime_bounds D σ δ t ht ?_).2
  intro ρ hρ
  have hb := pair_mixing_after_ceil D hD T hT half t δ hδ le_rfl ρ σ hρ hσ.1
  rw [hσ.2 t ht] at hb
  exact hb

theorem mixingTime_le_log (σ : Block (Spin (TorusSite d L))) (hσ : StationaryState D σ)
    (δ : ℝ) (hδ : 0 < δ) :
    mixingTime D σ δ ≤ max 0 (T * Real.log (8 * ((L^d : ℕ) : ℝ) / δ) / Real.log 2) := by
  let t := max 0 (T * Real.log (8 * ((L^d : ℕ) : ℝ) / δ) / Real.log 2)
  have ht : 0 ≤ t := le_max_left _ _
  refine (mixingTime_bounds D σ δ t ht ?_).2
  intro ρ hρ
  have hb := pair_mixing_after_log D hD T hT half t ht δ hδ (le_max_right _ _) ρ σ hρ hσ.1
  rw [hσ.2 t ht] at hb
  exact hb

end
end IsingStability.Stopped
