import FlipObservable
import FlipTelescope
import PositiveTraceNorm
import PinchOp

/-!
# The one-step and two-label bounds in equation (4.10)

No trace normalization, Hermiticity of the observable, or diagonality
of the exterior block is required.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq W]

theorem cqTest_flip_bound (A : Block (Label C S × W)) (ρ : Block W) (hρ : psd ρ)
    (i : C ⊕ S) (x : Label C S) :
    ‖cqTest A (atom (flipAt i x) ρ) - cqTest A (atom x ρ)‖ ≤
      (matrixTrace W ρ).re * xOsc i A := by
  rw [cqTest_flip_sub]
  have hp := psd_trace_mul_bound _ (deltaX i A) (pack_atom_psd x ρ hρ)
  rw [pack_atom_trace] at hp
  exact hp

theorem cqTest_pair_bound (A : Block (Label C S × W)) (ρ : Block W) (hρ : psd ρ)
    (x y : Label C S) :
    ‖cqTest A (atom x ρ) - cqTest A (atom y ρ)‖ ≤
      (matrixTrace W ρ).re * ∑ i ∈ diffFin x y, xOsc i A := by
  rw [Finset.mul_sum]
  exact flip_telescope (fun z => cqTest A (atom z ρ)) (fun i => (matrixTrace W ρ).re * xOsc i A)
    (cqTest_flip_bound A ρ hρ) x y

def pinchBall (A : Block (Label C S × W)) := packBlocks (readBlocks A)

theorem xOsc_pinch_le (i : C ⊕ S) (A : Block (Label C S × W)) :
    xOsc i (pinchBall A) ≤ xOsc i A :=
  pauliX_pinched_norm_le (flipAt i) (flipAt_involutive i) A

end
end IsingStability.Stopped
