import ThinSpin

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

open Filter Topology

variable {A : Type} [DecidableEq A]

theorem lower_run (p q : A → Spin A → ℝ) (hp : ∀ i x y, q i y ≤ p i x)
    (s : Finset ℝ) {n : ℕ} (a : Fin n → Toss A s) {x y : Spin A} (he : y ≤ x) :
    heatRun q s a y ≤ heatRun p s a x := by
  induction n generalizing x y with
  | zero => exact he
  | succ n ih =>
    rw [heatRun,heatRun]
    apply ih
    cases h : (a 0).1 with
    | none => exact he
    | some i =>
      intro j
      by_cases hj : j = i
      · subst j
        simp only [heatRing,Function.update_self,Bool.le_iff_imp,decide_eq_true_eq]
        exact fun hu => hu.trans (hp i x y)
      simp only [heatRing,Function.update_of_ne hj]
      exact he j

variable [Fintype A]

def topMass (p : A → Spin A → ℝ) (s : Finset ℝ) (x : Spin A) (n : ℕ) :=
  ∑ a : Fin n → Toss A s, wordMass (tossMass A s ((1:ℝ)/n)) a *
    ((Pi.single (fun _ : A => true) (1:ℝ) : Spin A → ℝ) (heatRun p s a x))

theorem topMass_limit (p : A → Spin A → ℝ) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (h1 : 1 ∈ s) (hp : ∀ i σ, p i σ ∈ s)
    (x : Spin A) :
    Tendsto (topMass p s x) atTop
      (𝓝 (evolveAt (heatQ p) 1 (Pi.single (fun _ => true) 1) x)) := by
  have hc : Continuous (fun Q : (Spin A → ℝ) →L[ℝ] (Spin A → ℝ) =>
      Q (Pi.single (fun _ => true) 1) x) :=
    (continuous_apply x).comp (continuous_id.clm_apply continuous_const)
  refine (hc.continuousAt.tendsto.comp (euler_limit (heatQ p) 1 zero_le_one)).congr' ?_
  filter_upwards with n
  exact (heatRun_mean p s hs h1 hp (1/n) n (Pi.single (fun _ => true) 1) x).symm

omit [Fintype A] in
theorem dominates (p q : A → Spin A → ℝ) (hp : ∀ i x y, q i y ≤ p i x)
    (s : Finset ℝ) {n : ℕ} (a : Fin n → Toss A s) (x : Spin A)
    (he : heatRun q s a (fun _ => false) = (fun _ => true)) :
    heatRun p s a x = (fun _ => true) := by
  have hu := lower_run p q hp s a (show (fun _ => false) ≤ x from fun _ => Bool.false_le _)
  rw [he] at hu
  exact le_antisymm (fun _ => Bool.le_true _) hu

theorem topMass_le (p q : A → Spin A → ℝ) (hp : ∀ i x y, q i y ≤ p i x)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (h1 : 1 ∈ s) (x : Spin A) :
    ∀ᶠ n : ℕ in atTop, topMass q s (fun _ => false) n ≤ topMass p s x n := by
  filter_upwards [eventual_word_law A s hs h1 1 zero_le_one] with n hn
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hn.2.2.1 a)
  by_cases he : heatRun q s a (fun _ => false) = fun _ => true
  · rw [dominates p q hp s a x he,he]
  simp only [Pi.single_apply,ite_eq_right he]
  split <;> norm_num

end
end IsingStability.Stopped.Censor
