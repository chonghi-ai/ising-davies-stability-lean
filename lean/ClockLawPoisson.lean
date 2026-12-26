import ClockLawGenerator
import ClockMarginal

/-!
# Exact projected laws at any positive uniformization rate

The two cylinder bounds and the ambient torus observable are evaluated
using the same ambient word and the same number of rings.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
    (e : A ↪ V) (s : Finset ℝ) (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
include hs h1

theorem clockState_poisson (rate : ℝ) (hr : 0 < rate) (t : ℝ) (x : A) (upper : Bool) :
    HasSum (fun n : ℕ => poissonWeight (rate*t) n *
      ∑ a : Fin n → Toss V s, wordMass (tossMass V s (1/rate)) a *
        cylinderResponse s p depth k x upper n (readClock e s ∘ a))
      (evolveAt (clockStateQ s p depth k) t (clockTest x upper) (clockStart depth k)) := by
  let ev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ClockStates A => ℝ)
    (clockStart depth k)).comp
      (ContinuousLinearMap.apply ℝ (ClockStates A → ℝ) (clockTest x upper))
  have h := ev.hasSum (poisson_operator_sum (clockStateQ s p depth k) rate hr t)
  simp only [map_smul, smul_eq_mul] at h
  apply h.congr_fun
  intro n
  have he := clockState_power e s p depth k hs h1 (1/rate) n (clockTest x upper)
  simp only [smul_eq_mul,clockTest_eval] at he
  rw [he]
  rfl

theorem clockState_cylinder (t : ℝ) (x : A) (upper : Bool) :
    cylinderMean s p depth k x upper t =
      evolveAt (clockStateQ s p depth k) t (clockTest x upper) (clockStart depth k) := by
  have : Nonempty A := ⟨x⟩
  let e := Function.Embedding.refl A
  have he : readClock e s = id := by
    funext a
    rcases a with ⟨_|i,m⟩
    · rfl
    · exact Prod.ext (clockSite_hit e i) rfl
  have h := clockState_poisson e s p depth k hs h1 (Fintype.card A) (by positivity) t x upper
  rw [he] at h
  exact h.tsum_eq

theorem clockDiff_power (hp : ∀ i σ, p i σ ∈ s) (hm : ∀ i, Monotone (p i))
    (δ : ℝ) (x : A) (n : ℕ) :
    wordEvent (tossMass V s δ) n (clockDiff e s p x) =
    (((1 + δ • heatQ p)^n) (spinObs x) (fun _ => true) -
      ((1 + δ • heatQ p)^n) (spinObs x) (fun _ => false)) / 2 := by
  cases n with
  | zero =>
    rw [wordEvent,Fintype.sum_unique,pow_zero]
    simp only [wordMass,Fin.prod_univ_zero,one_mul]
    have h (a : Fin 0 → Toss V s) : clockDiff e s p x a := by
      exact (by decide : true ≠ false)
    simp only [eventFlag, h, ↓reduceIte]
    change (1:ℝ) = (1 - -1) / 2
    norm_num
  | succ n =>
    have he : δ * (↑(n+1 : ℕ):ℝ) / ↑(n+1 : ℕ) = δ := by field_simp
    have hv := projected_event e s p hs h1 hp hm (δ * (↑(n+1 : ℕ):ℝ)) x (n+1)
    rw [disagreement_eq p s hs h1 hp hm, he] at hv
    exact hv

theorem clockDiff_poisson (hp : ∀ i σ, p i σ ∈ s) (hm : ∀ i, Monotone (p i))
    (rate : ℝ) (hr : 0 < rate) (t : ℝ) (x : A) :
    HasSum (fun n : ℕ => poissonWeight (rate*t) n *
      wordEvent (tossMass V s (1/rate)) n (clockDiff e s p x)) (heatGap p t x) := by
  have h := poisson_heat_observable p rate hr t (spinObs x)
  refine (((h (fun _ => true)).sub (h (fun _ => false))).div_const 2).congr_fun fun n => ?_
  rw [clockDiff_power e s p hs h1 hp hm, ← mul_div_assoc, mul_sub]

end
end IsingStability.Stopped

