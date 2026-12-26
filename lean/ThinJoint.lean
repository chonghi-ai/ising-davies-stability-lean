import ThinEscape
import PoissonHeat

/-! # Common-clock law and a single factorial bound for the two centre spins -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {V : Type} [DecidableEq V] [Fintype V] (s : Finset ℝ) (p q : V → Spin V → ℝ)
    (N : V → Finset V) (depth : V → ℕ) (D n : ℕ) (c : V)
    (hD : 0 < D) (hdeg : ∀ i, (N i).card ≤ D)
    (hstep : ∀ i j, j ∈ N i → depth j ≤ depth i + 1)
    (hl : ∀ i, depth i < n → ∀ x y, (∀ j ∈ N i, x j = y j) → p i x = q i y)
    (hc : depth c = 0)

def thinClockMass (t : ℝ) (k : ℕ) : ℝ :=
  poissonWeight (Fintype.card V*t) k * wordEvent (tossMass V s (1/(Fintype.card V:ℝ))) k
    (clockMismatch (Function.Embedding.refl V) (Function.Embedding.refl V) s p q id c)

def thinClockRisk (t : ℝ) : ℝ := ∑' k, thinClockMass s p q c t k

variable (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i x, p i x ∈ s) (hq : ∀ i x, q i x ∈ s) (t : ℝ) (ht : 0 ≤ t)
include hs h1 ht

include hD hdeg hstep hl hc in
theorem thinClock_factorial :
    Summable (thinClockMass s p q c t) ∧
    thinClockRisk s p q c t ≤ ((D:ℝ)*t)^(n+1) / ((n+1).factorial:ℝ) / D := by
  have : Nonempty V := ⟨c⟩
  let r : ℝ := Fintype.card V
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div,div_self hr.ne']
  have hw := tossMass_nonneg V s hs (by positivity : 0 ≤ 1/r) hsize
  have hm := poisson_moment D (n+1) (Nat.succ_pos _) hD r t hr
  have hle (k : ℕ) : thinClockMass s p q c t k ≤
      poissonWeight (r*t) k * speedBin D true k (n+1) (1/r) :=
    mul_le_mul_of_nonneg_left
      (thin_binomial s p q N depth D n c hD hdeg hstep hl hc hs h1 _ (by positivity) hsize k)
      (poisson_weight_nonneg _ (by positivity) _)
  have hn (k : ℕ) : 0 ≤ thinClockMass s p q c t k :=
    mul_nonneg (poisson_weight_nonneg _ (by positivity) _) (wordEvent_nonneg _ hw _)
  have hsum := Summable.of_nonneg_of_le hn hle hm.summable
  exact ⟨hsum,hasSum_le hle hsum.hasSum hm⟩

include hp hq in
theorem thinClock_means (hu : Summable (thinClockMass s p q c t)) (b : Bool) :
    |evolveAt (heatQ p) t (spinObs c) (fun _ => b) -
     evolveAt (heatQ q) t (spinObs c) (fun _ => b)| ≤ 2 * thinClockRisk s p q c t := by
  have : Nonempty V := ⟨c⟩
  let r : ℝ := Fintype.card V
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div,div_self hr.ne']
  have hw := tossMass_nonneg V s hs (by positivity : 0 ≤ 1/r) hsize
  let e := Function.Embedding.refl V
  let f (P : V → Spin V → ℝ) (k : ℕ) :=
    poissonWeight (r*t) k * ((1 + (1/r) • heatQ P)^k) (spinObs c) (fun _ => b)
  have hle (k : ℕ) : |f p k - f q k| ≤ 2 * thinClockMass s p q c t k := by
    unfold f thinClockMass
    rw [← mul_sub,abs_mul,abs_of_nonneg (poisson_weight_nonneg _ (by positivity) _),
      ← projected_mean e s p hs h1 hp,← projected_mean e s q hs h1 hq,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (clock_spin_error e e s p q id _ hw k c b)
      (poisson_weight_nonneg _ (by positivity) _)
  have hP := poisson_heat_observable p r hr t (spinObs c) (fun _ => b)
  have hQ := poisson_heat_observable q r hr t (spinObs c) (fun _ => b)
  exact abs_sub_le_iff.mpr ⟨hasSum_le (fun k => (abs_sub_le_iff.mp (hle k)).1)
    (hP.sub hQ) (hu.hasSum.mul_left 2),hasSum_le (fun k => (abs_sub_le_iff.mp (hle k)).2)
    (hQ.sub hP) (hu.hasSum.mul_left 2)⟩

end
end IsingStability.Stopped

