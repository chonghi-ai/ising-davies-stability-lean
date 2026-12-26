import MixingTimeAttained
import Lemma22

/-!
# Successive-time decay from a mixing-time bound

The integer induction starts at one. At zero steps the full trace
norm of the error can exceed one, so the estimate is stated for t ≥ T.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]

section General

variable (S : ℝ → EndBlock U) (X : EndBlock U)
  (hs : StateSemigroup S) (hx : StateProjection S X)
  (T : ℝ) (hT : 0 < T) (δ : ℝ) (hb : mixingDistance S X T ≤ δ)

include hs hx hT hb

theorem mixingDistance_steps (n : ℕ) :
    mixingDistance S X (((n+1 : ℕ) : ℝ) * T) ≤ δ^(n+1) := by
  induction n with
  | zero => simpa only [zero_add, Nat.cast_one, one_mul, pow_one] using hb
  | succ n ih =>
    have hδ := (mixing_bounds S X hs hx T hT.le).1.trans hb
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    have hn : 0 ≤ ((n+1 : ℕ) : ℝ) * T := by positivity
    exact ((mixing_at_successive_times S X hs hx).2 _ T hn hT.le).trans
      (mul_le_mul ih hb (mixing_bounds S X hs hx T hT.le).1 (pow_nonneg hδ _))

theorem mixingDistance_floor (t : ℝ) (ht : T ≤ t) :
    mixingDistance S X t ≤ δ^⌊t/T⌋₊ := by
  have ht' := hT.le.trans ht
  have hn : 1 ≤ ⌊t/T⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hT).mpr ht)
  have hnt := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht' hT.le))
  refine ((mixing_at_successive_times S X hs hx).1
    (show 0 ≤ (⌊t/T⌋₊ : ℝ)*T by positivity) ht' hnt).trans ?_
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [he]
  exact mixingDistance_steps S X hs hx T hT δ hb n

end General

variable (D : EndBlock U) (hD : IsGKLS D) (σ : Block U) (hσ : StationaryState D σ)
  (T : ℝ) (hT : 0 < T)

include hD hσ hT

theorem mixingDistance_of_mixingTime (δ : ℝ)
    (hne : ∃ s : ℝ, 0 ≤ s ∧ mixingDistance (flowLinear D) (replacement σ) s ≤ δ)
    (hb : mixingTime D σ δ ≤ T) (t : ℝ) (ht : T ≤ t) :
    mixingDistance (flowLinear D) (replacement σ) t ≤ δ^⌊t/T⌋₊ :=
  mixingDistance_floor _ _ (gkls_semigroup D hD) (gkls_replacement D hD σ hσ) T hT δ
    (mixingDistance_le_of_mixingTime D hD σ hσ δ hne T hb).2 t ht

theorem mixingDistance_half_decay
    (hne : ∃ s : ℝ, 0 ≤ s ∧ mixingDistance (flowLinear D) (replacement σ) s ≤ 1/2)
    (hb : mixingTime D σ (1/2) ≤ T) (t : ℝ) (ht : T ≤ t) :
    mixingDistance (flowLinear D) (replacement σ) t ≤ (1/2:ℝ)^⌊t/T⌋₊ ∧
    mixingDistance (flowLinear D) (replacement σ) t < 2 * Real.exp (-(Real.log 2 / T)*t) := by
  have he := mixingDistance_of_mixingTime D hD σ hσ T hT (1/2) hne hb t ht
  exact ⟨he, he.trans_lt (half_pow_floor_lt T hT t)⟩

end
end IsingStability.Stopped
