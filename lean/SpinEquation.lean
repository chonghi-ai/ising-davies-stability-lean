import ComparisonLaw
import DampedBarrier
import TaggedFTC

/-!
# Evolution of the two extremal spin means

The scalar functional uses the same initial pair for every observable.
Its derivative transfers the generator to the test function.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (p : V → Spin V → ℝ)

theorem heatQ_spin (i : V) (σ : Spin V) :
    heatQ p (spinObs i) σ = (2 * p i σ - 1) - spinObs i σ := by
  rw [heatQ_apply, Finset.sum_eq_single i]
  · simp only [weigh, spinObs, Function.update_self, smul_eq_mul]
    norm_num [spinSign]
    ring
  · intro j _ hj
    simp only [weigh, spinObs, Function.update_of_ne (Ne.symm hj), smul_eq_mul]
    ring
  · simp

def spinContrast (t : ℝ) : (Spin V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (evolveAt (heatQ p) t f (fun _ => true) -
    evolveAt (heatQ p) t f (fun _ => false)) / 2
  map_add' f g := by simp only [evolveAt,map_add,Pi.add_apply]; ring
  map_smul' a f := by
    simp only [evolveAt,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem spinContrast_spin (t : ℝ) (i : V) :
    spinContrast p t (spinObs i) = heatGap p t i := rfl

theorem spinContrast_deriv (f : Spin V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => spinContrast p u f) (spinContrast p t (heatQ p f)) t := by
  have he (σ : Spin V) := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Spin V => ℝ) σ).hasFDerivAt.comp_hasDerivAt t
      (evolveAt_deriv_right (heatQ p) t f)
  exact ((he (fun _ => true)).sub (he (fun _ => false))).div_const 2

theorem spin_rate_solution (f : ℝ → ℝ) (c : ℝ) (h0 : f 0 = 1)
    (hr : ∀ t, HasDerivAt f (-c * f t) t) (t : ℝ) :
    f t = Real.exp (-c*t) := by
  have hd (s : ℝ) : HasDerivAt (fun u => f u * Real.exp (c*u)) 0 s := by
    have h : HasDerivAt (fun u => Real.exp (c*u)) (c * Real.exp (c*s)) s := by
      simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm] using hasDerivAt_exp_smul_const c s
    apply ((hr s).mul h).congr_deriv
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [h0,mul_zero,Real.exp_zero,one_mul] at h
  rw [neg_mul, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

end
end IsingStability.Stopped

