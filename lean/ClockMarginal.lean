import ClockProjection

/-! # Each marginal converges to its own semigroup on the same time grid. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
    (e : A ↪ V) (s : Finset ℝ) (p : A → Spin A → ℝ)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (hp : ∀ i x, p i x ∈ s)

include hs h1 hp in
theorem projected_mean (δ : ℝ) (n : ℕ) (f : Spin A → ℝ) (x : Spin A) :
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s δ) a •
      f (heatRun p s (readClock e s ∘ a) x)) = ((1 + δ • heatQ p)^n) f x := by
  induction n generalizing x with
  | zero =>
    rw [Fintype.sum_unique, pow_zero]
    simp only [wordMass, Fin.prod_univ_zero, one_smul, heatRun]
    rfl
  | succ n ih =>
    rw [word_sum_succ _ n (fun a => f (heatRun p s (readClock e s ∘ a) x)), pow_succ']
    have hc (t : Toss V s) (a : Fin n → Toss V s) :
        readClock e s ∘ Fin.cons t a = Fin.cons (readClock e s t) (readClock e s ∘ a) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp only [hc, heatRun_cons, ih, readClock]
    let g := ((1 + δ • heatQ p)^n) f
    exact (clock_mean e s hs h1 δ (fun i u => g (heatRing p i u x)) (fun _ => rfl)).trans
      (heatRing_mean p s hs h1 hp δ g x)

def clockDiff (i : A) {n : ℕ} (a : Fin n → Toss V s) : Prop :=
  clockRun e s p a true i ≠ clockRun e s p a false i

include hs h1 hp in
theorem projected_event (hm : ∀ i, Monotone (p i)) (T : ℝ) (i : A) (n : ℕ) :
    wordEvent (tossMass V s (T/n)) n (clockDiff e s p i) = disagreement p s T i n := by
  rw [disagreement_eq p s hs h1 hp hm, ← projected_mean e s p hs h1 hp,
    ← projected_mean e s p hs h1 hp, ← Finset.sum_sub_distrib,
    div_eq_mul_inv _ (2:ℝ), Finset.sum_mul]
  unfold wordEvent
  apply Fintype.sum_congr
  intro a
  have ho := ordered_spin_indicator (heatRun_order p s hm (readClock e s ∘ a)) i
  have hh : eventFlag (clockDiff e s p i a) =
      (spinObs i (clockRun e s p a true) - spinObs i (clockRun e s p a false)) / 2 := by
    unfold eventFlag clockDiff clockRun
    convert ho using 1
    split <;> simp_all only [↓reduceIte]
  rw [hh]
  simp only [clockRun, smul_eq_mul]
  ring

include hs h1 hp in
theorem projected_event_limit (hm : ∀ i, Monotone (p i)) (T : ℝ) (hT : 0 ≤ T) (i : A) :
    Tendsto (fun n : ℕ => wordEvent (tossMass V s (T/n)) n (clockDiff e s p i))
      atTop (𝓝 (heatGap p T i)) := by
  simp only [projected_event e s p hs h1 hp hm]
  exact disagreement_limit p s hs h1 hp hm T hT i

end
end IsingStability.Stopped

