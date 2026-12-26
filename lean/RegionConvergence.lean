import RegionDistance
import MixingResult

/-! # From a mask estimate to the limiting channel on all matrices -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical

open Filter Topology
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

structure RegionMixing (B c : ℝ) : Prop where
  bound : ∀ t, 0 ≤ t → ∀ M, traceNorm
    (flowLinear (regionSubsystem J h β κ A) t M - regionXi J h β A p M) ≤
    (B * Real.exp (-c*t) + 2 * frozenWorst J h β A t) * traceNorm M
  limit : ∀ M, Tendsto (fun t => flowLinear (regionSubsystem J h β κ A) t M)
    atTop (𝓝 (regionXi J h β A p M))
  projection : StateProjection (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A p)
  distance : ∀ t, 0 ≤ t →
    2 * frozenWorst J h β A t ≤
      mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A p) t ∧
    mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A p) t ≤
      B * Real.exp (-c*t) + 2 * frozenWorst J h β A t

theorem regionMixing_of_mask (hl : 3 ≤ L) (hk : 0 ≤ κ) (hm : SectorMatch κ A p)
    (B c : ℝ) (hc : 0 < c) (hmask : ∀ (O : Block (Spin ↥A)), ‖O‖ ≤ 1 →
      ∀ t : ℝ, 0 ≤ t →
        let E := EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O
        ‖E - pairMask (fun σ τ => p σ = p τ) E‖ ≤ B * Real.exp (-c*t)) :
    RegionMixing J h β κ A p B c := by
  let D := regionSubsystem J h β κ A
  let X := regionXi J h β A p
  let g := fun t => B * Real.exp (-c*t) + 2 * frozenWorst J h β A t
  have hD := regionSubsystem_gkls J h β κ A hk
  have hu (t : ℝ) (ht : 0 ≤ t) (M) :
      traceNorm (flowLinear D t M - X M) ≤ g t * traceNorm M := by
    apply traceNorm_le
    intro O hO
    rw [flowLinear_apply,Matrix.sub_mul,map_sub,trace_flow_dual_real _ hD,
      flowDual_eq_exp _ hD,regionXi_trace,← map_sub,← Matrix.mul_sub]
    refine (traceNorm_test_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg M))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hmask O hO t ht) (regionFiber_bound J h β κ A p hl hm O hO t))
  have hlim (M) : Tendsto (fun t => flowLinear D t M) atTop (𝓝 (X M)) := by
    apply block_limit_of_traceNorm
    have hg : Tendsto g atTop (𝓝 0) := by
      simpa [g] using (decay_limit B c hc).add ((frozenWorst_limit hl J h β A).const_mul 2)
    exact squeeze_zero' (.of_forall fun _ => traceNorm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => hu t ht M)
      (by simpa using hg.mul_const (traceNorm M))
  have hx := projection_of_limit _ (gkls_semigroup _ hD) X (fun M _ => hlim M)
  refine ⟨hu,hlim,hx,fun t ht =>
    ⟨regionDistance_lower J h β κ A p hl hk hx t ht,mixing_le _ _ t _ ?_⟩⟩
  intro ρ hρ
  simpa only [traceNorm_state ρ hρ,mul_one] using hu t ht ρ

end
end IsingStability.Stopped

