import HeatDiagonal

/-!
# The finite heat-bath kernel and classical total variation

The transition kernel is the evolution of the point indicators. Each
initial spin configuration is tested separately. The classical distance
includes a factor of one half. Duality with bounded real functions and
closedness of all time constraints are proved directly on the finite set.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

def classicalKernel (t : ℝ) (x y : Spin (TorusSite d L)) : ℝ :=
  evolveAt (heatQ (torusProb J h β)) t (Pi.single y 1) x

def classicalTV (t : ℝ) (x : Spin (TorusSite d L)) : ℝ :=
  (∑ y, |classicalKernel J h β t x y - gibbsProb J h β y|) / 2

def classicalTime (d L : ℕ) (J h β a : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ x : Spin (TorusSite d L), classicalTV J h β t x ≤ a}

theorem classical_kernel_test (t : ℝ) (f : Spin (TorusSite d L) → ℝ)
    (x : Spin (TorusSite d L)) :
    evolveAt (heatQ (torusProb J h β)) t f x =
      ∑ y, classicalKernel J h β t x y * f y := by
  have hf : f = ∑ y, f y • Pi.single y (1:ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  unfold classicalKernel evolveAt
  conv_lhs => rw [hf]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem classical_kernel_add (s t : ℝ) (x y : Spin (TorusSite d L)) :
    classicalKernel J h β (s+t) x y =
      ∑ z, classicalKernel J h β s x z * classicalKernel J h β t z y := by
  have he := classical_kernel_test J h β s
    (evolveAt (heatQ (torusProb J h β)) t (Pi.single y 1)) x
  unfold classicalKernel evolveAt at *
  rw [EntryFlow.exp_add (heatQ (torusProb (d := d) (b := L) J h β)) s t, mul_apply_eq_comp]
  exact he

theorem classical_error (t : ℝ) (f : Spin (TorusSite d L) → ℝ)
    (x : Spin (TorusSite d L)) :
    evolveAt (heatQ (torusProb J h β)) t f x - ∑ y, gibbsProb J h β y * f y =
      ∑ y, (classicalKernel J h β t x y - gibbsProb J h β y) * f y := by
  rw [classical_kernel_test, ← Finset.sum_sub_distrib]
  simp only [sub_mul]

theorem classical_tv_test (t : ℝ) (f : Spin (TorusSite d L) → ℝ)
    (C : ℝ) (hf : ∀ y, |f y| ≤ C) (x : Spin (TorusSite d L)) :
    |evolveAt (heatQ (torusProb J h β)) t f x - ∑ y, gibbsProb J h β y * f y| ≤
      2 * classicalTV J h β t x * C := by
  rw [classical_error, classicalTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)

theorem classical_tv_attains (t : ℝ) (x : Spin (TorusSite d L)) :
    ∃ f : Spin (TorusSite d L) → ℝ, (∀ y, |f y| ≤ 1) ∧
      evolveAt (heatQ (torusProb J h β)) t f x - ∑ y, gibbsProb J h β y * f y =
        2 * classicalTV J h β t x := by
  let g := fun y => classicalKernel J h β t x y - gibbsProb J h β y
  refine ⟨fun y => if 0 ≤ g y then 1 else -1,fun y => ?_,?_⟩
  · dsimp only
    split <;> norm_num
  rw [classical_error, classicalTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change g y * (if 0 ≤ g y then 1 else -1) = |g y|
  split
  · next h => rw [mul_one, abs_of_nonneg h]
  · next h => rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]

theorem classical_kernel_continuous (x y : Spin (TorusSite d L)) :
    Continuous (fun t => classicalKernel J h β t x y) := by
  have he : Continuous (fun t => evolveAt (heatQ (torusProb J h β)) t (Pi.single y 1)) :=
    continuous_iff_continuousAt.mpr fun t => (evolveAt_deriv _ t _).continuousAt
  exact (continuous_apply x).comp he

theorem classical_tv_continuous (x : Spin (TorusSite d L)) :
    Continuous (fun t => classicalTV J h β t x) := by
  unfold classicalTV
  exact (continuous_finsetSum _ fun y _ =>
    ((classical_kernel_continuous J h β x y).sub continuous_const).abs).div_const _

theorem classical_time_closed (a : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∀ x : Spin (TorusSite d L), classicalTV J h β t x ≤ a} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_Ici.inter (isClosed_iInter fun x =>
    isClosed_le (classical_tv_continuous J h β x) continuous_const)

end
end IsingStability.Stopped
