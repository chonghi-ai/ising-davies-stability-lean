import Uniform48
import ClassicalMarkov
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The low-temperature obstruction for parameter families

Both polarised configurations have controlled escape rates at every site.
An integrating factor gives a lower bound for each diagonal kernel entry.
Testing the two laws with a single spin then gives a lower bound on the
gap used in the common finite test. The time is real throughout.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

/-- Each polarised configuration has the same upper bound on its
per-site escape rate, with no restriction on the sign of the field. -/
theorem polar_rate {d L : ℕ} (hL : 3 ≤ L) (m : Model) (b : Bool) (i : TorusSite d L) :
    (if b then 1 - torusProb m.J m.h m.β i (fun _ => b)
      else torusProb m.J m.h m.β i (fun _ => b)) ≤
      1 / (1 + Real.exp (2 * deficit d m)) := by
  simp only [torusProb, graphField, Finset.sum_const, torusNbr_card hL,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [← isingRate_loss, isingRate, one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply add_le_add_right
  apply Real.exp_le_exp.mpr
  unfold deficit K H
  cases b <;> norm_num [isingLoss, spinSign]
  · linarith only [mul_le_mul_of_nonneg_left (le_abs_self m.h) m.hb]
  · linarith only [mul_le_mul_of_nonneg_left (neg_le_abs m.h) m.hb]

/-- Integrating factor for a diagonal transition probability. -/
theorem lower_flow {f g : ℝ → ℝ} {a : ℝ} (hzero : f 0 = 1)
    (hd : ∀ t, HasDerivAt f (g t) t) (hb : ∀ t, 0 ≤ t → -(a * f t) ≤ g t)
    (t : ℝ) (ht : 0 ≤ t) : Real.exp (-(a*t)) ≤ f t := by
  let F := fun s => Real.exp (a*s) * f s
  have hF (s : ℝ) : HasDerivAt F (Real.exp (a*s) * (a*f s + g s)) s := by
    apply ((((hasDerivAt_id' s).const_mul a).exp).mul (hd s)).congr_deriv
    ring
  have hm : MonotoneOn F (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).hasDerivWithinAt)
    intro s hs
    have hs0 : 0 ≤ s := interior_subset hs
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [hb s hs0])
  have he := hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr ht) ht
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  simpa only [F, mul_zero, Real.exp_zero, hzero, one_mul] using he

/-- For an observable with nonnegative entries, only updates changing
the constant configuration can contribute to its loss there. -/
theorem start_drift {d L : ℕ} (m : Model) (b : Bool) (r : ℝ)
    (hr : ∀ i : TorusSite d L,
      (if b then 1 - torusProb m.J m.h m.β i (fun _ => b)
       else torusProb m.J m.h m.β i (fun _ => b)) ≤ r)
    (f : Spin (TorusSite d L) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    -((((L^d : ℕ) : ℝ) * r) * f (fun _ => b)) ≤
      heatQ (torusProb m.J m.h m.β) f (fun _ => b) := by
  let x : Spin (TorusSite d L) := fun _ => b
  rw [heatQ_apply]
  calc
    _ = ∑ _i : TorusSite d L, -(r * f x) := by
      rw [Finset.sum_const, Finset.card_univ, torusSite_card, nsmul_eq_mul]
      dsimp only [x]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let p := torusProb m.J m.h m.β i x
      have hp : p ∈ Set.Icc (0:ℝ) 1 := torusProb_mem _ _ _ _ _
      have he : Function.update x i b = x := Function.update_eq_self i x
      have hw := mul_le_mul_of_nonneg_right (hr i) (hf x)
      change -(r * f x) ≤ p * f (Function.update x i true) +
        (1-p) * f (Function.update x i false) - f x
      change (if b then 1-p else p) * f x ≤ r * f x at hw
      cases b
      · rw [he]
        simp only [Bool.false_eq_true, ite_false] at hw
        linarith only [hw, mul_nonneg hp.1 (hf (Function.update x i true))]
      · rw [he]
        simp only [ite_true] at hw
        linarith only [hw, mul_nonneg (sub_nonneg.mpr hp.2) (hf (Function.update x i false))]

theorem start_mass {d L : ℕ} (m : Model) (b : Bool) (r : ℝ)
    (hr : ∀ i : TorusSite d L,
      (if b then 1 - torusProb m.J m.h m.β i (fun _ => b)
       else torusProb m.J m.h m.β i (fun _ => b)) ≤ r)
    (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-((((L^d : ℕ) : ℝ) * r) * t)) ≤
      classicalKernel (d := d) (L := L) m.J m.h m.β t (fun _ => b) (fun _ => b) := by
  let x : Spin (TorusSite d L) := fun _ => b
  let Q := heatQ (torusProb (d := d) (b := L) m.J m.h m.β)
  let e : Spin (TorusSite d L) → ℝ := Pi.single x 1
  refine lower_flow (f := fun s => evolveAt Q s e x)
    (g := fun s => Q (evolveAt Q s e) x) ?_ ?_ ?_ t ht
  · simp only [evolveAt_zero, e, Pi.single_eq_same]
  · intro s
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin (TorusSite d L) => ℝ) x).hasFDerivAt.comp_hasDerivAt s (evolveAt_deriv Q s e)
  · intro s hs
    exact start_drift m b r hr (evolveAt Q s e)
      (fun y => classical_kernel_nonneg m.J m.h m.β s hs y x)

/-- The two diagonal return probabilities give a lower bound for the
half-difference of spin means. Each nonnegative shifted spin observable
is estimated by retaining just the atom at its starting configuration. -/
theorem polar_gap {d L : ℕ} (hL : 3 ≤ L) (m : Model) (t : ℝ) (ht : 0 ≤ t) :
    classicalKernel (d := d) (L := L) m.J m.h m.β t (fun _ => true) (fun _ => true) +
      classicalKernel (d := d) (L := L) m.J m.h m.β t (fun _ => false) (fun _ => false) -
      1 ≤ uTorus d L hL m.J m.h m.β t := by
  let i : TorusSite d L := fun _ => ⟨0, by omega⟩
  let p : Spin (TorusSite d L) := fun _ => true
  let n : Spin (TorusSite d L) := fun _ => false
  let P := classicalKernel (d := d) (L := L) m.J m.h m.β t
  have hp : P p p * (1 + spinObs i p) ≤ ∑ y, P p y * (1 + spinObs i y) := by
    refine Finset.single_le_sum (f := fun y => P p y * (1 + spinObs i y)) ?_
      (Finset.mem_univ p)
    intro y _
    refine mul_nonneg (classical_kernel_nonneg _ _ _ t ht p y) ?_
    unfold spinObs spinSign
    split <;> norm_num
  have hn : P n n * (1 - spinObs i n) ≤ ∑ y, P n y * (1 - spinObs i y) := by
    refine Finset.single_le_sum (f := fun y => P n y * (1 - spinObs i y)) ?_
      (Finset.mem_univ n)
    intro y _
    refine mul_nonneg (classical_kernel_nonneg _ _ _ t ht n y) ?_
    unfold spinObs spinSign
    split <;> norm_num
  rw [show spinObs i p = 1 by rfl] at hp
  rw [show spinObs i n = -1 by rfl] at hn
  simp only [P, mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, classical_kernel_sum] at hp hn
  change P p p + P n n - 1 ≤ heatGap (torusProb m.J m.h m.β) t i
  unfold heatGap P
  rw [classical_kernel_test, classical_kernel_test]
  linarith only [hp, hn]

/-- Both polarised starts use the same sign-independent rate cap. -/
theorem polar_exp {d L : ℕ} (hL : 3 ≤ L) (m : Model) (t : ℝ) (ht : 0 ≤ t) :
    2 * Real.exp (-(((L^d : ℕ) : ℝ) * t / (1 + Real.exp (2 * deficit d m)))) - 1 ≤
      uTorus d L hL m.J m.h m.β t := by
  let z := 1 + Real.exp (2 * deficit d m)
  have hm (b : Bool) := start_mass m b (1/z) (polar_rate hL m b) t ht
  apply le_trans _ (polar_gap hL m t ht)
  rw [two_mul, show ((L^d : ℕ) : ℝ) * t / (1 + Real.exp (2 * deficit d m)) =
    ((L^d : ℕ) : ℝ) * (1/z) * t by dsimp only [z]; ring]
  exact sub_le_sub (add_le_add (hm true) (hm false)) le_rfl

/-- Linear consequence in exactly the form consumed by Batch 48. -/
theorem polar_bound (d : ℕ) (F : Set Model) : PolarBound d F := by
  intro L hL t ht m _
  apply le_trans _ (polar_exp (d := d) hL m t ht.le)
  rw [mul_assoc (2:ℝ) _ t, mul_div_assoc]
  linarith only [Real.add_one_le_exp (-(((L^d : ℕ) : ℝ) * t / (1 + Real.exp (2 * deficit d m))))]

/-- The low-temperature obstruction in the necessity direction of Theorem 1.2. -/
theorem bounded_of_relax_or_rapid {d : ℕ} {κ : ℝ} {F : Set Model}
    (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F) : Bounded d F :=
  half_bounded (polar_bound d F) (half_test hd hk h)

/-- Equation (6.10) at the attained half-mixing time, with the full trace norm. -/
theorem escape_three {d : ℕ} {κ : ℝ} (m : Model) (hk : 0 ≤ κ) :
    Real.log (4/3) / ((3:ℝ)^d) * (1 + Real.exp (2 * deficit d m)) ≤
      gibbsHalfTime d m.J m.h m.β κ 3 := by
  let τ := gibbsHalfTime d m.J m.h m.β κ 3
  have hh := quantum_heat_decay d m.J m.h m.β κ m.hJ.le m.hb hk
  have ht : 0 < τ := hh.positive 3 le_rfl
  have hu : uTorus d 3 le_rfl m.J m.h m.β τ ≤ 1/2 := by
    simpa only [div_self ht.ne', Nat.floor_one, pow_one] using
      hh.bound 3 le_rfl τ ht le_rfl τ le_rfl
  have he := (polar_exp (d := d) le_rfl m τ ht.le).trans hu
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_neg] at he
  let z := 1 + Real.exp (2 * deficit d m)
  have hl : Real.log (4/3) ≤ 3^d * τ / z := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 4/3)).mpr
    apply (inv_le_inv₀ (by positivity) (by norm_num : (0:ℝ) < 4/3)).mp
    norm_num
    dsimp only [z]
    linarith only [he]
  have hr := (le_div_iff₀ (by dsimp only [z]; positivity : 0 < z)).mp hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 3^d), mul_comm _ ((3:ℝ)^d)]
  exact hr

end
end IsingStability.Stopped.Family48
