import Lemma45
import StoppedPositive

namespace IsingStability.Stopped
open Filter
set_option autoImplicit false
set_option pp.proofs false

#print TaggedPartition
#print Fine
#print HasTaggedIntegral
#print taggedIntegral
#check fine_exists
#check HasTaggedIntegral.unique
#check HasTaggedIntegral.integral_eq
#check HasTaggedIntegral.tendsto_right
#check HasTaggedIntegral.map
#check tagged_ftc
#check blockFlow_series
#check blockFlow_restricted
#check stopped_derivative
#check stopped_hasIntegral
#check stopped_duhamel
#check no_flux_intertwines
#check block_stopped
#check two_generator_identity
#check model_generator_identity
#check marginal_hasIntegral
#check marginal_decomposition
#check single_flow_packed
#check matrixExit_eq
#check matrixExit_hasIntegral
#check stopped_decomposition
#check torus_stopped_decomposition
#check killedFlow_pos
#check singleFlow_pos
#check singleFlow_trace
#check exit_mass_balance
#check spin_exit_mass
#check killedFlow_trace_antitone
#check exitIntegral_monotone
#check survivorTerm_pos
#check propagatedExit_pos
#check propagatedExit_integral_pos
#check propagatedExit_integral_trace
#check propagatedExit_trace_eq_flux
#check propagatedExit_trace_eq
#check propagatedExit_integral_bounds

example {A : Type} [Fintype A] (f : ℝ → Block A) : matrixIntegral 0 f = 0 :=
  matrixIntegral_zero_time f

example {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : Y →L[ℝ] Y) (G : X →L[ℝ] X) (R : X →L[ℝ] Y)
    (hr : ∀ x, A (R x) = R (G x)) (x : X) (T : ℝ) (hT : 0 ≤ T) :
    evolveAt A T (R x) = R (evolveAt G T x) :=
  no_flux_intertwines A G R hr hT x

-- Nonconstant flux, verifying the orientation and normalization of the integral.
example (T : ℝ) (hT : 0 ≤ T) : taggedIntegral T (fun s => 2 * s) = T^2 := by
  have hd (s : ℝ) : HasDerivAt (fun u => u^2) (2*s) s := by
    rw [show (fun u : ℝ => u^2) = ((fun v : ℝ => v) * (fun v : ℝ => v)) by funext t; exact pow_two t]
    exact ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).congr_deriv (by simp [two_mul])
  simpa using primitive_integral hT hd (by fun_prop : Continuous (fun s : ℝ => 2*s))

example : taggedIntegral 3 (fun _ => (7:ℝ)) = 21 := by
  rw [taggedIntegral_const (by norm_num),smul_eq_mul]
  norm_num

example : Tendsto (rightSum 3 (fun _ => (7:ℝ))) atTop (nhds 21) := by
  have h := (hasTaggedIntegral_const 3 (7:ℝ)).tendsto_right (by norm_num)
  norm_num [smul_eq_mul] at h
  exact h

example (T : ℝ) (hT : 0 ≤ T) (x : ℂ) (n : ℕ) (hn : 0 < n) :
    rightSum T (fun _ => x) n = T • x := by
  rw [← taggedSum_right hT n hn, taggedSum_const]

example (T : ℝ) (hT : 0 ≤ T) (x : ℂ) : taggedIntegral T (fun _ => x) = T • x :=
  taggedIntegral_const hT x

end IsingStability.Stopped
