import FlowTestDual
import TraceIntegralTest
import FlipObservable
import StoppedPositive
import InitialPair

/-!
# Equation (4.9) as a scalar tagged integral

Both copies use the same exterior block. The integrand uses the actual
trace dual of the cut flow, evaluated at the remaining time T-s.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

def traceEnd (T : ℝ) (y : Survivors C S E) (A : Block (Basis3 C S E)) : ℂ :=
  let L := cutGen g J h β κ K
  matrixTrace _ ((EntryFlow.flow L T (packBlocks (survivorMarginal .first y)) -
    EntryFlow.flow L T (packBlocks (survivorMarginal .second y))) * A)

def traceLive (T : ℝ) (y : Survivors C S E) (A : Block (Basis3 C S E)) : ℂ :=
  let v := blockFlow (survivorGen g J h β κ K) T y
  cqTest A (survivorMarginal .first v) - cqTest A (survivorMarginal .second v)

def traceOut (T : ℝ) (y : Survivors C S E) (A : Block (Basis3 C S E)) (s : ℝ) : ℂ :=
  let z := departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y)
  let D := flowDual (cutGen g J h β κ K) (T-s) A
  cqTest D (outgoingMarginal .first z) - cqTest D (outgoingMarginal .second z)

variable (hk : 0 ≤ κ) (hK : IsGKLS K) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors C S E) (A : Block (Basis3 C S E))

include hk hK hT in
theorem traceOut_hasIntegral :
    HasTaggedIntegral T (traceOut g J h β κ K T y A)
      (traceEnd g J h β κ K T y A - traceLive g J h β κ K T y A) := by
  have hi (a : Side) := hasIntegral_trace_test
    (f := matrixExit g J h β κ K a T y) (matrixExit_hasIntegral g J h β κ K a hT y) A
  have hs := (hi .first).sub (hi .second)
  simp only [Matrix.sub_mul, map_sub] at hs
  rw [sub_sub_sub_comm] at hs
  unfold traceEnd traceLive
  simp only [Matrix.sub_mul, map_sub, cqTest_apply]
  refine hs.congr ?_
  intro s _
  simp only [traceOut, cqTest_apply, matrixExit,
    trace_flow_dual_real _ (cutGen_gkls g J h β κ K hk hK)]

include hk hK hT in
theorem stopped_trace_identity (c : C) (η : Label C S) (ρ : Block (Spin E)) :
    let L := cutGen g J h β κ K
    let x := initialBlocks c η ρ
    matrixTrace _ ((EntryFlow.flow L T (packBlocks (atom (flipAt (.inl c) η) ρ)) -
      EntryFlow.flow L T (packBlocks (atom η ρ))) * A) =
        traceLive g J h β κ K T x A + taggedIntegral T (traceOut g J h β κ K T x A) := by
  intro L x
  rw [(traceOut_hasIntegral g J h β κ K hk hK hT x A).integral_eq hT, add_sub_cancel]
  simp only [traceEnd, x, initialBlocks_first, initialBlocks_second, L]

end
end IsingStability.Stopped
