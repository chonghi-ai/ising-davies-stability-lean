import PauliTrace
import TraceDual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Norms of maps on the full matrix algebra

We use real-linear maps as in the state generator. The operator norm is
induced by the matrix L² operator norm on both sides. For a complex-linear
map this is the same supremum over inputs as in the complex convention.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

section Maps
variable {U : Type} [Fintype U] [DecidableEq U]

def inducedNorm (G : EndBlock U) : ℝ :=
  ‖G.toContinuousLinearMap‖

theorem inducedNorm_nonneg (G : EndBlock U) : 0 ≤ inducedNorm G :=
  norm_nonneg _

theorem inducedNorm_bound (G : EndBlock U) (O : Block U) :
    ‖G O‖ ≤ inducedNorm G * ‖O‖ :=
  G.toContinuousLinearMap.le_opNorm O

theorem inducedNorm_le (G : EndBlock U) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ O, ‖G O‖ ≤ c * ‖O‖) : inducedNorm G ≤ c :=
  G.toContinuousLinearMap.opNorm_le_bound hc h

theorem dual_map_csmul (G : EndBlock U) (c : ℂ) (O : Block U) :
    observableDual G (c • O) = c • observableDual G O := by
  ext i j
  rw [observableDual_apply, Matrix.smul_apply, observableDual_apply, Matrix.mul_smul,
    matrixTrace_csmul]

theorem dual_add (G H : EndBlock U) :
    observableDual (G + H) = observableDual G + observableDual H := by
  apply LinearMap.ext
  intro O
  ext i j
  simp only [LinearMap.add_apply, observableDual_apply, Matrix.add_apply, Matrix.add_mul,
    map_add]

theorem dual_smul (r : ℝ) (G : EndBlock U) :
    observableDual (r • G) = r • observableDual G := by
  apply LinearMap.ext
  intro O
  ext i j
  simp only [LinearMap.smul_apply, observableDual_apply, Matrix.smul_apply, Matrix.smul_mul,
    map_smul]

theorem dual_sum {A : Type} (s : Finset A) (D : A → EndBlock U) :
    observableDual (∑ a ∈ s, D a) = ∑ a ∈ s, observableDual (D a) := by
  apply LinearMap.ext
  intro O
  ext i j
  simp only [observableDual_apply, sum_at, Matrix.sum_mul, map_sum, Matrix.sum_apply]

end Maps

section Local
variable {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]

theorem onSupport_average_zero (G : EndBlock (Spin {i // P i}))
    (hz : ∀ c : ℂ, G (c • (1 : Block (Spin {i // P i}))) = 0)
    (O : Block (Spin V)) : onSupport P G (pauliAverage P O) = 0 := by
  apply (relabelBlock (supportSplit P)).injective
  rw [map_zero]
  ext ⟨s,i⟩ ⟨t,j⟩
  have h := onSupport_sector P G (pauliAverage P O) s t
  rw [pauliAverage_sector, hz] at h
  exact congrArg (fun M => M i j) h

/-- The weights include all spectator sites, even for overlapping supports. -/
def perturbWeight {A : Type} (p : A → V → Prop)
    (K : ∀ a, EndBlock (Spin {x // p a x})) [∀ a, DecidablePred (p a)] (a : A) : ℝ :=
  inducedNorm (observableDual (onSupport (p a) (K a)))

theorem perturbWeight_nonneg {A : Type} (p : A → V → Prop)
    (K : ∀ a, EndBlock (Spin {x // p a x})) [∀ a, DecidablePred (p a)] (a : A) :
    0 ≤ perturbWeight p K a := inducedNorm_nonneg _

end Local
end
end IsingStability.Stopped
