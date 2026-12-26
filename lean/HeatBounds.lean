import ClassicalWords
import WordLaw

/-!
# Range of the classical disagreement and the heat-bath gap

Every admissible word law gives a probability in the unit interval.
Eventual admissibility is enough for the continuous-time limit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

variable {V : Type} [Fintype V] [DecidableEq V] (p : V → Spin V → ℝ) (s : Finset ℝ)

theorem heatGap_zero (x : V) : heatGap p 0 x = 1 := by
  norm_num [heatGap, evolveAt_zero, spinObs, spinSign]

theorem disagreement_mem_of_law (T : ℝ) (x : V) (n : ℕ)
    (hw : ∀ a : Fin n → Toss V s, 0 ≤ wordMass (tossMass V s (T/n)) a)
    (hu : (∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a) = 1) :
    disagreement p s T x n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold disagreement
  constructor
  · apply Finset.sum_nonneg
    intro a _
    rw [smul_eq_mul]
    exact mul_nonneg (hw a) (by split <;> norm_num)
  · apply le_trans _ hu.le
    apply Finset.sum_le_sum
    intro a _
    rw [smul_eq_mul]
    exact mul_le_of_le_one_right (hw a) (by split <;> norm_num)

variable (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (h1 : 1 ∈ s)

include hs h1 in
theorem disagreement_mem (T : ℝ) (hT : 0 ≤ T) (x : V) (n : ℕ)
    (hsize : (Fintype.card V:ℝ) * (T/n) ≤ 1) :
    disagreement p s T x n ∈ Set.Icc (0 : ℝ) 1 :=
  disagreement_mem_of_law p s T x n
    (wordMass_nonneg _ (tossMass_nonneg V s hs (by positivity) hsize))
    (wordMass_total _ (tossMass_total V s hs h1 _) n)

include hs h1 in
theorem heatGap_mem (hp : ∀ i σ, p i σ ∈ s) (hm : ∀ i, Monotone (p i))
    (T : ℝ) (hT : 0 ≤ T) (x : V) : heatGap p T x ∈ Set.Icc (0 : ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (disagreement_limit p s hs h1 hp hm T hT x)
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  exact disagreement_mem_of_law p s T x n hn.2.2.1 hn.2.2.2

theorem disagreement_empty (T : ℝ) (x : V) : disagreement p s T x 0 = 1 := by
  simp [disagreement, wordMass, heatRun]

include hs h1 in
theorem disagreement_zero_time (hp : ∀ i σ, p i σ ∈ s) (hm : ∀ i, Monotone (p i))
    (x : V) (n : ℕ) : disagreement p s 0 x n = 1 := by
  rw [disagreement_eq p s hs h1 hp hm]
  simp only [zero_div, zero_smul, add_zero, one_pow]
  change (spinSign true - spinSign false) / 2 = 1
  norm_num [spinSign]

end
end IsingStability.Stopped
