import ChartFlow
import MixingDistance

/-!
# Change of basis for a limiting channel and its error profile

Transport the entire set of trace errors on inputs of trace one.
No property of the time bound, or of a stationary replacement,
is needed for this change of coordinates.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)

theorem isState_relabel (ρ : Block U) (hρ : IsState ρ) : IsState (relabelBlock e ρ) := by
  refine ⟨⟨by rw [relabelBlock_adjoint, hρ.1.1], fun v => ?_⟩,
    (relabelBlock_trace e ρ).trans hρ.2⟩
  have he : (∑ i, ∑ j, star (v (e i)) * ρ i j * v (e j)) =
      ∑ i, ∑ j, star (v i) * relabelBlock e ρ i j * v j := by
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp only [relabelBlock_apply, Equiv.symm_apply_apply]
  rw [← he]
  exact hρ.1.2 (fun i => v (e i))

variable [DecidableEq U] [DecidableEq V]

theorem traceNorm_relabel (Y : Block U) :
    traceNorm (relabelBlock e Y) = traceNorm Y := by
  apply le_antisymm
  · apply traceNorm_le
    intro A hA
    rw [relabelBlock_pairing]
    exact traceNorm_test _ _ ((relabelBlock_norm _ _).trans_le hA)
  · apply traceNorm_le
    intro A hA
    have hb := traceNorm_test (relabelBlock e Y) (relabelBlock e A)
      ((relabelBlock_norm _ _).trans_le hA)
    rwa [relabelBlock_pairing, relabelBlock_symm_apply] at hb

theorem mixingDistance_relabel (D X : EndBlock U) :
    mixingDistance (flowLinear (relabelOp e D)) (relabelOp e X) =
      mixingDistance (flowLinear D) X := by
  funext t
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    refine ⟨_,isState_relabel e.symm σ hσ,?_⟩
    rw [flowLinear_apply, flowLinear_apply, flow_relabel, relabelOp_eval, ← map_sub,
      traceNorm_relabel]
  · rintro ⟨ρ,hρ,rfl⟩
    refine ⟨_,isState_relabel e ρ hρ,?_⟩
    rw [flowLinear_apply, flowLinear_apply, flow_relabel, relabelOp_eval, ← map_sub,
      traceNorm_relabel, relabelBlock_symm_apply]

def LimitTimeBound (D : EndBlock U) (TimeBound : (ℝ → ℝ) → Prop) : Prop :=
  ∃ X : EndBlock U, (∀ ρ : Block U, IsState ρ →
    Tendsto (fun t : ℝ => flowLinear D t ρ) atTop (𝓝 (X ρ))) ∧
    TimeBound (mixingDistance (flowLinear D) X)

theorem limitTimeBound_relabel (D : EndBlock U) (F : EndBlock V)
    (he : relabelOp e D = F) (TimeBound : (ℝ → ℝ) → Prop) (h : LimitTimeBound D TimeBound) :
    LimitTimeBound F TimeBound := by
  subst F
  obtain ⟨X,hlim,hb⟩ := h
  refine ⟨relabelOp e X,?_,by rwa [mixingDistance_relabel]⟩
  intro σ hσ
  have hc : Continuous (relabelBlock e) :=
    (relabelBlock e).toLinearMap.toContinuousLinearMap.continuous
  simp only [flowLinear_apply, flow_relabel, relabelOp_eval]
  exact (hc.tendsto _).comp (hlim _ (isState_relabel e.symm σ hσ))

end
end IsingStability.Stopped
