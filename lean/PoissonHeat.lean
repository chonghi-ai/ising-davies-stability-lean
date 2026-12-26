import PoissonWeight
import PositiveExp
import ClassicalWords
import SpeedEvents

/-!
# Uniformization of a finite heat-bath chain

Poisson weights turn the powers of one marked update into the exact
exponential of the heat generator. Algebraically any positive rate
works. For a probability law the rate must dominate the number of
sites and the time must be nonnegative.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem poisson_operator_sum {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (Q : E) (rate : ℝ) (hrate : 0 < rate) (t : ℝ) :
    HasSum (fun n : ℕ => poissonWeight (rate*t) n • ((1 + (1/rate) • Q)^n))
      (NormedSpace.exp (t • Q)) := by
  have hh := (EntryFlow.exp_terms (1 + (1/rate) • Q) (rate*t)).const_smul (Real.exp (-(rate*t)))
  have he : (rate*t) • (1 + (1/rate) • Q) = t • (rate • (1:E) + Q) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm t rate,
      show (rate*t)*(1/rate) = t by field_simp]
  rw [he, EntryFlow.exp_shift, smul_smul, ← Real.exp_add, mul_comm t rate, neg_add_cancel,
    Real.exp_zero, one_smul] at hh
  simpa only [poissonWeight, smul_smul, ← mul_div_assoc] using hh

variable {A : Type} [DecidableEq A] [Fintype A] (p : A → Spin A → ℝ)

theorem poisson_heat_observable (rate : ℝ) (hrate : 0 < rate) (t : ℝ)
    (f : Spin A → ℝ) (x : Spin A) :
    HasSum (fun n : ℕ => poissonWeight (rate*t) n * ((1 + (1/rate) • heatQ p)^n) f x)
      (evolveAt (heatQ p) t f x) := by
  let ev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin A => ℝ) x).comp
      (ContinuousLinearMap.apply ℝ (Spin A → ℝ) f)
  have h := ev.hasSum (poisson_operator_sum (heatQ p) rate hrate t)
  simp only [map_smul, smul_eq_mul] at h
  exact h

variable (s : Finset ℝ) (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1)
  (h1 : 1 ∈ s) (hp : ∀ i x, p i x ∈ s) (hm : ∀ i, Monotone (p i))
include hs h1 hp hm

theorem heat_event_power (δ : ℝ) (i : A) (n : ℕ) :
    wordEvent (tossMass A s δ) n (fun a =>
      heatRun p s a (fun _ => true) i ≠ heatRun p s a (fun _ => false) i) =
    (((1 + δ • heatQ p)^n) (spinObs i) (fun _ => true) -
      ((1 + δ • heatQ p)^n) (spinObs i) (fun _ => false)) / 2 := by
  rw [← heatRun_mean p s hs h1 hp, ← heatRun_mean p s hs h1 hp,
      ← Finset.sum_sub_distrib, div_eq_mul_inv _ (2:ℝ), Finset.sum_mul]
  unfold wordEvent
  apply Fintype.sum_congr
  intro a
  have ho := ordered_spin_indicator (heatRun_order p s hm a) i
  have he : eventFlag (heatRun p s a (fun _ => true) i ≠ heatRun p s a (fun _ => false) i) =
      (spinObs i (heatRun p s a (fun _ => true)) - spinObs i (heatRun p s a (fun _ => false))) / 2 := by
    unfold eventFlag
    convert ho using 1
    split <;> simp_all only [↓reduceIte]
  rw [he]
  simp only [smul_eq_mul]
  ring

theorem poisson_heat_gap (rate : ℝ) (hrate : 0 < rate) (t : ℝ) (i : A) :
    HasSum (fun n : ℕ => poissonWeight (rate*t) n *
      wordEvent (tossMass A s (1/rate)) n (fun a =>
        heatRun p s a (fun _ => true) i ≠ heatRun p s a (fun _ => false) i))
      (heatGap p t i) := by
  have h := poisson_heat_observable p rate hrate t (spinObs i)
  refine (((h (fun _ => true)).sub (h (fun _ => false))).div_const 2).congr_fun fun n => ?_
  rw [heat_event_power p s hs h1 hp hm, ← mul_div_assoc, mul_sub]

end
end IsingStability.Stopped
