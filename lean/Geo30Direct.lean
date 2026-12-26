import Geo30

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L a : ℕ}

/-- The scalar 1/6 is an auxiliary parameter in the generic geometric bound.
It gives coefficient 9, which dominates 8 and excludes n = 0 on nonempty sets. -/
theorem positive_n {n : ℕ} {ε : ℝ} (I : Finset (TorusSite d L)) (hi : I.Nonempty)
    (he' : ε < 1/2) (hex : Real.exp ((I.card:ℝ)^2/(4*(1/6:ℝ)^2)*(1/2)^n)-1 ≤ ε) : 0 < n := by
  by_contra! h
  have hu : 1 ≤ (I.card:ℝ) := by exact_mod_cast (show 1 ≤ I.card from Finset.card_pos.mpr hi)
  rw [show n = 0 by omega,pow_zero,mul_one] at hex
  have hv := Real.add_one_le_exp ((I.card:ℝ)^2 / (4*(1/6:ℝ)^2))
  rw [show (I.card:ℝ)^2 / (4*(1/6:ℝ)^2) = 9*(I.card:ℝ)^2 by ring] at hex hv
  nlinarith

def Direct (a : ℕ) (Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop) : Prop :=
  ∀ I X Y : Finset (TorusSite d L), X ⊆ I → Y ⊆ I → Disjoint X Y →
    ∀ n : ℕ, 0 < n → (∀ x ∈ X, ∀ y ∈ Y, n*a ≤ torusDepth x y) →
    ∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → Real.exp ((I.card:ℝ)^2 * 8 * (1/2)^n)-1 ≤ ε →
    ∀ c : ℝ, 0 < c → P Test (I \ X) c → P Test (I \ Y) c →
    ∀ A W, Test I A W → A ≤ ((1-ε)/(1-2*ε))*c*((∑ x ∈ I \ X, W x)+(∑ x ∈ I \ Y, W x))

theorem direct_step {Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}
    (hs : Direct a Test) : Step (1/6) a Test := by
  intro I X Y hx hy hd n hn ε he he' hex
  rcases I.eq_empty_or_nonempty with hi|hi
  · subst I
    exact hs _ X Y hx hy hd 1 (by decide) (fun x h => (Finset.notMem_empty x (hx h)).elim)
      ε he he' (by simpa using he)
  refine hs I X Y hx hy hd n (positive_n I hi he' hex) hn ε he he' ?_
  refine le_trans (sub_le_sub ?_ le_rfl) hex
  apply Real.exp_le_exp.mpr
  rw [show (I.card:ℝ)^2 / (4*(1/6:ℝ)^2) = 9*(I.card:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (I.card:ℝ)]) (by positivity)

theorem direct (hd : 0 < d) (ha : 0 < a)
    (base : ℕ → ℝ) (hb : ∀ n, 0 < base n) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L →
      ∀ Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop,
      (∀ I A W, Test I A W → ∀ x, 0 ≤ W x) →
      (∀ I n, I.card ≤ n → P Test I (base n)) →
      Direct a Test → ∀ I, P Test I C := by
  obtain ⟨C,hC,h⟩ := uniform hd (by norm_num : (0:ℝ) < 1/6) ha base hb
  exact ⟨C,hC,fun L hl Test hn ht hs => h L hl Test hn ht (direct_step hs)⟩

end
end IsingStability.Stopped.Geo
