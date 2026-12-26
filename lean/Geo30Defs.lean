import Rows29Uniform

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L : ℕ}

def P (Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop)
    (I : Finset (TorusSite d L)) (c : ℝ) : Prop :=
  ∀ A W, Test I A W → A ≤ c * ∑ x ∈ I, W x

def Step (p : ℝ) (a : ℕ)
    (Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop) : Prop :=
  ∀ I X Y : Finset (TorusSite d L), X ⊆ I → Y ⊆ I → Disjoint X Y →
    ∀ n : ℕ, (∀ x ∈ X, ∀ y ∈ Y, n*a ≤ torusDepth x y) →
    ∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → Real.exp ((I.card:ℝ)^2 / (4*p^2)*(1/2)^n)-1 ≤ ε →
    ∀ c : ℝ, 0 < c → P Test (I \ X) c → P Test (I \ Y) c →
    ∀ A W, Test I A W → A ≤ ((1-ε)/(1-2*ε))*c*((∑ x ∈ I \ X, W x)+(∑ x ∈ I \ Y, W x))

theorem mono {Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}
    (hn : ∀ I A W, Test I A W → ∀ x, 0 ≤ W x)
    {I : Finset (TorusSite d L)} {c c' : ℝ} (h : c ≤ c') (ht : P Test I c) : P Test I c' :=
  fun A W he => (ht A W he).trans
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun x _ => hn I A W he x))

end
end IsingStability.Stopped.Geo
