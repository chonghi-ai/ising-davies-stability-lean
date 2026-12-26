import RestrictedFlow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The stopped derivative in Lemma 4.5

The surviving space X and the single-copy space Y need not coincide.
Only the identity between the two generators and the outgoing flux is used.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def evolveAt (A : X →L[ℝ] X) (t : ℝ) (x : X) : X :=
  NormedSpace.exp (t • A) x

theorem evolveAt_zero (A : X →L[ℝ] X) (x : X) : evolveAt A 0 x = x := by
  have hz : (0 : ℝ) • A = 0 := by ext v; change (0 : ℝ) • A v = 0; simp
  rw [evolveAt, hz, NormedSpace.exp_zero]
  rfl

variable [CompleteSpace X] [CompleteSpace Y]

theorem evolveAt_deriv (A : X →L[ℝ] X) (t : ℝ) (x : X) :
    HasDerivAt (fun u => evolveAt A u x) (A (evolveAt A t x)) t := by
  have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at h
  exact h

theorem evolveAt_deriv_right (A : X →L[ℝ] X) (t : ℝ) (x : X) :
    HasDerivAt (fun u => evolveAt A u x) (evolveAt A t (A x)) t := by
  have h := (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at h
  exact h

/-- Differentiate the product at any real time. The propagated survivor
term cancels, leaving the negative propagated exit contribution. -/
theorem stopped_derivative (A : Y →L[ℝ] Y) (G : X →L[ℝ] X) (R F : X →L[ℝ] Y)
    (h : ∀ x, A (R x) = R (G x) + F x) (T : ℝ) (x : X) (s : ℝ) :
    HasDerivAt (fun u : ℝ => evolveAt A (T-u) (R (evolveAt G u x)))
      (-(evolveAt A (T-s) (F (evolveAt G s x)))) s := by
  have ha := (hasDerivAt_exp_smul_const A (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  have hr := R.hasFDerivAt.comp_hasDerivAt s (evolveAt_deriv G s x)
  apply (ha.clm_apply hr).congr_deriv
  change (-1:ℝ) • evolveAt A (T-s) (A (R (evolveAt G s x))) +
    evolveAt A (T-s) (R (G (evolveAt G s x))) = _
  rw [neg_one_smul, h]
  unfold evolveAt
  rw [map_add]
  abel

/-- The flux integrand is continuous on the whole real line. -/
theorem exit_continuous (A : Y →L[ℝ] Y) (G : X →L[ℝ] X) (F : X →L[ℝ] Y)
    (T : ℝ) (x : X) :
    Continuous (fun u : ℝ => evolveAt A (T-u) (F (evolveAt G u x))) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have ha := (hasDerivAt_exp_smul_const A (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  have hf := F.hasFDerivAt.comp_hasDerivAt s (evolveAt_deriv G s x)
  exact (ha.clm_apply hf).continuousAt

end
end IsingStability.Stopped
