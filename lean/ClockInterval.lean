import ClockRealization

/-!
# The exact interval of possible terminal disagreement probabilities

For a fixed window, a single time and arbitrary exterior histories,
every value between the two cylinder means is attained.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (x : A)

omit [Fintype A] in
theorem cylinder_response_bounds (z : ∀ n, (Fin n → Toss A s) → ℝ)
    (hz : LocalResponse s p depth k x z) (n : ℕ) (a : Fin n → Toss A s) :
    cylinderResponse s p depth k x false n a ≤ z n a ∧
    z n a ≤ cylinderResponse s p depth k x true n a := by
  simp only [cylinderResponse,Bool.false_eq_true,↓reduceIte]
  constructor
  · unfold eventFlag
    split
    · next h => exact ((hz n a).2 1 (fun W hW => ite_eq_left (h W hW))).ge
    · exact (hz n a).1.1
  · unfold eventFlag
    split
    · exact (hz n a).1.2
    · next h =>
      apply le_of_eq
      exact (hz n a).2 0 (fun W hW => ite_eq_right (fun hv => h ⟨W,hW,hv⟩))

theorem markedWindow_between (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (t y : ℝ) (ht : 0 ≤ t) (hw : MarkedWindow s p depth k x t y) :
    y ∈ Set.Icc (cylinderMean s p depth k x false t) (cylinderMean s p depth k x true t) := by
  obtain ⟨z,hz,he⟩ := hw
  let r := (Fintype.card A:ℝ)
  have : Nonempty A := ⟨x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div,div_self hr.ne']
  have hmass {n : ℕ} := wordMass_nonneg (n := n) _ (tossMass_nonneg A s hs (by positivity : 0 ≤ 1/r) hsize)
  have hwt := poisson_weight_nonneg (r*t) (mul_nonneg hr.le ht)
  have hc (b : Bool) := (response_series s p depth k x hs h1 t ht _
    (cylinder_local s p depth k x b)).hasSum
  have h := cylinder_response_bounds s p depth k x z hz
  constructor
  · apply hasSum_le _ (hc false) he
    intro n
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (h n a).1 (hmass a)) (hwt n)
  · apply hasSum_le _ he (hc true)
    intro n
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (h n a).2 (hmass a)) (hwt n)

theorem siteClockWindow_iff_between (hp : ∀ i σ, p i σ ∈ s)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (t y : ℝ) (ht : 0 ≤ t) :
    SiteClockWindow s p depth k x t y ↔
    y ∈ Set.Icc (cylinderMean s p depth k x false t) (cylinderMean s p depth k x true t) := by
  rw [← markedWindow_iff_siteClock s p depth k x hp hs t y ht]
  exact ⟨markedWindow_between s p depth k x hs h1 t y ht, fun hy =>
    markedWindow_of_between s p depth k x t y hy.1 hy.2 hs h1 ht⟩

end
end IsingStability.Stopped

