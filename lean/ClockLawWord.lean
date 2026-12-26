import ClockLawProfile
import ClockLawMarks

/-!
# Exact pushforward to the marked-word distribution

Null site letters in the general word calculus have zero mass at the
superposition rate. This is a finite-sum identity at each word length.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} (s : Finset ℝ) {n : ℕ}

theorem clockEncode_injective :
    Function.Injective (clockEncode (A := A) (n := n) s) := by
  intro c c' h
  apply Prod.ext
  · exact funext fun j => Option.some.inj (congrArg Prod.fst (congrFun h j))
  · exact funext fun j => congrArg Prod.snd (congrFun h j)

def cellProduct (m : Fin n → ↥s) : ℝ := ∏ j, Midpoint.mass s (m j).val

variable [Fintype A] [Nonempty A]

theorem clockEncode_outside (a : Fin n → Toss A s) (ha : a ∉ Set.range (clockEncode s)) :
    wordMass (tossMass A s (1 / (Fintype.card A:ℝ))) a = 0 := by
  have hn : ∃ j, (a j).1 = none := by
    by_contra! h
    refine ha ⟨(fun j => (a j).1.get (Option.isSome_iff_ne_none.mpr (h j)),
      fun j => (a j).2), ?_⟩
    exact funext fun j => Prod.ext (Option.some_get _) rfl
  obtain ⟨j,hj⟩ := hn
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have hr : 0 < (Fintype.card A:ℝ) := by positivity
  simp [tossMass,hj,hr.ne']

theorem clockEncode_mass (t : ℝ) (c : (Fin n → A) × (Fin n → ↥s)) :
    orderedClockMass A t n * cellProduct s c.2 =
      poissonWeight (Fintype.card A * t) n *
        wordMass (tossMass A s (1 / (Fintype.card A:ℝ))) (clockEncode s c) := by
  rw [orderedClock_superpose, mul_assoc]
  simp only [wordMass,tossMass,clockEncode,Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,cellProduct]

theorem clockEncode_average (t : ℝ) (z : (Fin n → Toss A s) → ℝ) :
    (∑ u : Fin n → A, ∑ m : Fin n → ↥s,
      orderedClockMass A t n * cellProduct s m * z (clockEncode s (u,m))) =
      poissonWeight (Fintype.card A * t) n *
        ∑ a, wordMass (tossMass A s (1 / (Fintype.card A:ℝ))) a * z a := by
  rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_of_injective (clockEncode s) (clockEncode_injective s)
  · intro a ha
    rw [clockEncode_outside s a ha, zero_mul, mul_zero]
  · intro c
    rw [← mul_assoc, clockEncode_mass s t c]

theorem clockEncode_normalized (A : Type) [Fintype A] [Nonempty A]
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (t : ℝ) :
    HasSum (fun n : ℕ => ∑ _ : Fin n → A, ∑ m : Fin n → ↥s,
      orderedClockMass A t n * cellProduct s m) 1 := by
  refine (poisson_weight_sum (Fintype.card A * t)).congr_fun fun n => ?_
  have h := clockEncode_average (A := A) (n := n) s t (fun _ => 1)
  rw [show (∑ a : Fin n → Toss A s, wordMass (tossMass A s (1 / (Fintype.card A:ℝ))) a * 1) = 1 by
    simp only [mul_one,wordMass_total _ (tossMass_total A s hs h1 _) n]] at h
  simpa only [mul_one] using h

end
end IsingStability.Stopped

