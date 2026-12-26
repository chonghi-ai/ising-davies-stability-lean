import Ancilla
import TraceDual

/-!
# Trace dual of the finite-time physical channel

The same trace pairing as for the generator is used here. In particular
there is no conjugation in the pairing. A GKLS representation implies
complex homogeneity of the full flow, including off-diagonal matrix units.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U : Type} [Fintype U] (H : Block U →ₗ[ℝ] Block U)

/-- The entrywise exponential considered as a real-linear map. -/
def flowLinear (t : ℝ) : Block U →ₗ[ℝ] Block U where
  toFun := EntryFlow.flow H t
  map_add' := EntryFlow.flow_map_add H t
  map_smul' r M := by
    unfold EntryFlow.flow
    rw [show EntryFlow.encode (r • M) = r • EntryFlow.encode M from rfl, map_smul]
    rfl

theorem flowLinear_apply (t : ℝ) (M : Block U) :
    flowLinear H t M = EntryFlow.flow H t M := rfl

variable [DecidableEq U]

def flowDual (t : ℝ) : Block U →ₗ[ℝ] Block U :=
  observableDual (flowLinear H t)

theorem flowDual_apply (t : ℝ) (A : Block U) (i j : U) :
    flowDual H t A i j =
      matrixTrace U (EntryFlow.flow H t (Matrix.single j i 1) * A) := rfl

theorem trace_flow_dual_real (hH : IsGKLS H) (t : ℝ) (M A : Block U) :
    matrixTrace U (EntryFlow.flow H t M * A) = matrixTrace U (M * flowDual H t A) := by
  have hc (z : ℂ) (B : Block U) : flowLinear H t (z • B) = z • flowLinear H t B :=
    hH.flow_map_complex t z B
  change matrixTrace U (flowLinear H t M * A) = _
  rw [block_decompose M]
  simp only [map_sum, Matrix.sum_mul, hc, Matrix.smul_mul, matrixTrace_csmul,
    matrixTrace_single_mul, flowDual, observableDual_apply]

theorem trace_flow_dual (hH : IsGKLS H) (t : ℝ) (_ht : 0 ≤ t) (M A : Block U) :
    matrixTrace U (EntryFlow.flow H t M * A) = matrixTrace U (M * flowDual H t A) :=
  trace_flow_dual_real H hH t M A

theorem flowDual_unique (hH : IsGKLS H) (t : ℝ) (A B : Block U)
    (h : ∀ M, matrixTrace U (EntryFlow.flow H t M * A) = matrixTrace U (M * B)) :
    flowDual H t A = B :=
  matrixTrace_separates fun M => (trace_flow_dual_real H hH t M A).symm.trans (h M)

end
end IsingStability.Stopped
