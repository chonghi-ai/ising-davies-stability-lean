import ClockLawCount

/-!
# Superposition from site-count marginals and order symmetry

The profile law is the product of the single-site Poisson probabilities.
Exchangeability is only imposed on site labels after forgetting the marks
and spins. The calculation never divides by the probability of a profile.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def ExchangeableClockLaw (t : ℝ) (w : ∀ n : ℕ, (Fin n → A) → ℝ) : Prop :=
  (∀ n u (π : Equiv.Perm (Fin n)), w n (u ∘ π) = w n u) ∧
  (∀ n (u : Fin n → A),
    (∑ v : {v : Fin n → A // clockProfile v = clockProfile u}, w n v.val) =
      ∏ i, poissonWeight t (clockProfile u i))

def orderedClockMass (A : Type) [Fintype A] (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(Fintype.card A * t)) * t^n / n.factorial

theorem orderedClock_profile (t : ℝ) (u : Fin n → A) :
    (∑ _ : {v : Fin n → A // clockProfile v = clockProfile u}, orderedClockMass A t n) =
      ∏ i, poissonWeight t (clockProfile u i) := by
  let C := Fintype.card {v : Fin n → A // clockProfile v = clockProfile u}
  have hC : (C:ℝ) * (∏ i, ((clockProfile u i).factorial:ℝ)) = n.factorial := by
    exact_mod_cast clockProfile_factorial u
  have hP : 0 < (∏ i, ((clockProfile u i).factorial:ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  unfold poissonWeight orderedClockMass
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul,
    mul_neg, Finset.prod_pow_eq_pow_sum, clockProfile_sum, ← mul_div_assoc]
  rw [div_eq_div_iff (by positivity) hP.ne']
  conv_rhs => rw [← hC]
  unfold C
  ring

theorem exchangeableClock_iff (t : ℝ) (w : ∀ n : ℕ, (Fin n → A) → ℝ) :
    ExchangeableClockLaw t w ↔ ∀ n u, w n u = orderedClockMass A t n := by
  constructor
  · rintro ⟨he,hp⟩ n u
    let S := {v : Fin n → A // clockProfile v = clockProfile u}
    have hv (v : S) : w n v.val = w n u := by
      obtain ⟨π,hπ⟩ := clockProfile_reorder u v.val v.property
      rw [← hπ, he]
    have h := (hp n u).trans (orderedClock_profile t u).symm
    simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have : Nonempty S := ⟨⟨u,rfl⟩⟩
    exact mul_left_cancel₀ (by positivity : (Fintype.card S:ℝ) ≠ 0) h
  · intro h
    refine ⟨fun n u π => (h n _).trans (h n u).symm, ?_⟩
    intro n u
    simp only [h]
    exact orderedClock_profile t u

theorem orderedClock_superpose (A : Type) [Fintype A] [Nonempty A] (t : ℝ) (n : ℕ) :
    orderedClockMass A t n =
      poissonWeight (Fintype.card A * t) n * (1 / (Fintype.card A:ℝ))^n := by
  unfold orderedClockMass poissonWeight
  rw [div_mul_eq_mul_div, mul_assoc, ← mul_pow, show (Fintype.card A:ℝ) * t *
    (1 / (Fintype.card A:ℝ)) = t by field_simp]

end
end IsingStability.Stopped

