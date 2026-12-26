import HeatBath
import FiniteWords
import ProductLimit

/-!
# Ordered classical copies on the shared finite update space

The two initial states use the same word. The first symbol acts first on
configurations, so in the observable recursion the remaining word is
averaged before the first symbol. Order converts disagreement into the
half-difference of the two spin means for each word separately.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

variable {V : Type} [DecidableEq V] (p : V → Spin V → ℝ) (s : Finset ℝ)

def heatRing (i : Option V) (u : ℝ) (x : Spin V) : Spin V :=
  match i with
  | none => x
  | some j => Function.update x j (decide (u ≤ p j x))

theorem heatRing_mono (hm : ∀ i, Monotone (p i)) (i : Option V) (u : ℝ) :
    Monotone (heatRing p i u) := by
  intro x y hxy
  cases i with
  | none => exact hxy
  | some i =>
    intro j
    by_cases h : j = i
    · subst j
      simp only [heatRing, Function.update_self, Bool.le_iff_imp, decide_eq_true_eq]
      exact fun hu => hu.trans (hm i hxy)
    · simp only [heatRing, Function.update_of_ne h]
      exact hxy j

def heatRun : {n : ℕ} → (Fin n → Toss V s) → Spin V → Spin V
  | 0, _, x => x
  | n+1, a, x => heatRun (n := n) (fun i => a i.succ)
      (heatRing p (a 0).1 (Midpoint.mark s (a 0).2.val) x)

theorem heatRun_cons {n : ℕ} (t : Toss V s) (b : Fin n → Toss V s) (x : Spin V) :
    heatRun p s (Fin.cons t b) x =
      heatRun p s b (heatRing p t.1 (Midpoint.mark s t.2.val) x) := by
  rw [heatRun]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem heatRun_mono (hm : ∀ i, Monotone (p i)) {n : ℕ} (a : Fin n → Toss V s) :
    Monotone (heatRun p s a) := by
  induction n with
  | zero =>
    intro x y hxy
    simpa only [heatRun] using hxy
  | succ n ih =>
    intro x y hxy
    rw [heatRun, heatRun]
    exact ih (fun i => a i.succ) (heatRing_mono p hm _ _ hxy)

theorem heatRun_order (hm : ∀ i, Monotone (p i)) {n : ℕ} (a : Fin n → Toss V s) :
    heatRun p s a (fun _ => false) ≤ heatRun p s a (fun _ => true) :=
  heatRun_mono p s hm a (fun _ => Bool.false_le true)

omit [DecidableEq V] in
theorem ordered_spin_indicator {x y : Spin V} (hxy : x ≤ y) (i : V) :
    (if y i ≠ x i then (1 : ℝ) else 0) = (spinObs i y - spinObs i x) / 2 := by
  have h := hxy i
  unfold spinObs spinSign
  cases hy : y i <;> cases hx : x i <;> norm_num
  rw [hx, hy] at h
  exact (by decide : ¬true ≤ false) h

variable [Fintype V]

/-- The sum uses the indicator of disagreement on the common word space. -/
def disagreement (T : ℝ) (x : V) (n : ℕ) : ℝ :=
  ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a •
    (if heatRun p s a (fun _ => true) x ≠ heatRun p s a (fun _ => false) x then (1 : ℝ) else 0)

variable (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (h1 : 1 ∈ s) (hp : ∀ i σ, p i σ ∈ s)

include hs h1 hp in
theorem heatRing_mean (δ : ℝ) (f : Spin V → ℝ) (x : Spin V) :
    (∑ a : Toss V s, tossMass V s δ a • f (heatRing p a.1 (Midpoint.mark s a.2.val) x)) =
      (1 + δ • heatQ p) f x := by
  have ha := toss_average V s hs h1 δ (f x) (fun i u => f (heatRing p (some i) u x))
  have hmark (i : V) : (∑ t ∈ s, Midpoint.mass s t •
      f (heatRing p (some i) (Midpoint.mark s t) x)) =
      weigh (p i x) (fun b => f (Function.update x i b)) :=
    (Midpoint.joint_average s hs h1 (hp i x) (hp i x)
      (fun b _ => f (Function.update x i b))).trans (weighPair_fst _ _ _)
  refine Eq.trans ?_ (ha.trans ?_)
  · apply Fintype.sum_congr
    rintro ⟨i,u⟩
    cases i <;> rfl
  · change _ = f x + δ • heatQ p f x
    simp only [hmark, heatQ_apply]

include hs h1 hp in
theorem heatRun_mean (δ : ℝ) (n : ℕ) (f : Spin V → ℝ) (x : Spin V) :
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s δ) a • f (heatRun p s a x)) =
      ((1 + δ • heatQ p)^n) f x := by
  induction n generalizing x with
  | zero =>
    rw [Fintype.sum_unique, pow_zero]
    simp only [wordMass, Fin.prod_univ_zero, one_smul, heatRun]
    rfl
  | succ n ih =>
    rw [word_sum_succ (tossMass V s δ) n (fun a => f (heatRun p s a x)), pow_succ']
    simp only [heatRun_cons, ih]
    exact heatRing_mean p s hs h1 hp δ (((1 + δ • heatQ p)^n) f) x

include hs h1 hp in
theorem disagreement_eq (hm : ∀ i, Monotone (p i)) (T : ℝ) (x : V) (n : ℕ) :
    disagreement p s T x n =
      (((1 + (T/n) • heatQ p)^n) (spinObs x) (fun _ => true) -
       ((1 + (T/n) • heatQ p)^n) (spinObs x) (fun _ => false)) / 2 := by
  unfold disagreement
  rw [← heatRun_mean p s hs h1 hp, ← heatRun_mean p s hs h1 hp,
      ← Finset.sum_sub_distrib, div_eq_mul_inv _ (2 : ℝ), Finset.sum_mul]
  apply Fintype.sum_congr
  intro a
  rw [ordered_spin_indicator (heatRun_order p s hm a)]
  simp only [smul_eq_mul]
  ring

include hs h1 hp in
theorem disagreement_limit (hm : ∀ i, Monotone (p i)) (T : ℝ) (hT : 0 ≤ T) (x : V) :
    Tendsto (disagreement p s T x) atTop (nhds (heatGap p T x)) := by
  have hv (σ : Spin V) : Continuous
      (fun A : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) => A (spinObs x) σ) :=
    (continuous_apply σ).comp (continuous_id.clm_apply continuous_const)
  have h (σ : Spin V) := (hv σ).continuousAt.tendsto.comp (euler_limit (heatQ p) T hT)
  rw [show disagreement p s T x = _ from funext (disagreement_eq p s hs h1 hp hm T x)]
  exact ((h (fun _ => true)).sub (h (fun _ => false))).div_const 2

end
end IsingStability.Stopped
