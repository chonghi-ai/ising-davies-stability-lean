import ThermoLimit

/-!
# Local uniform convergence in time

On a fixed interval the same radius works simultaneously at all times.
This also passes continuity of the finite semigroups to the limit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem speedTerm_time_mono (d R : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    speedTerm d R t ≤ speedTerm d R T := by
  unfold speedTerm
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT (by positivity)) R)
    (by positivity)

theorem uTorus_continuous (d b : ℕ) (hb : 3 ≤ b) (J h β : ℝ) :
    Continuous (uTorus d b hb J h β) := by
  let x : TorusSite d b := fun _ => ⟨0,by omega⟩
  have he : Continuous (fun t => evolveAt (heatQ (torusProb J h β)) t (spinObs x)) :=
    continuous_iff_continuousAt.mpr fun t => (evolveAt_deriv _ t _).continuousAt
  exact (((continuous_apply (fun _ => true)).comp he).sub
    ((continuous_apply (fun _ => false)).comp he)).div_const 2

variable {d : ℕ} {J h β : ℝ} (hp : PairComparison d J h β)
include hp

theorem sideGap_uniform (T : ℝ) :
    TendstoUniformlyOn (fun b t => sideGap d J h β t b)
      (uInfinity d J h β) atTop (Set.Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨R,hR,hεR⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((speedTerm_tendsto_zero d T).eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_ge_atTop (2*R+3)] with b hb t ht
  rw [dist_comm, Real.dist_eq, sideGap_eq _ _ _ _ _ b (by omega)]
  exact ((uInfinity_bound hp t ht.1 R hR b hb).trans
    (speedTerm_time_mono d R ht.1 ht.2)).trans_lt hεR

theorem uInfinity_continuousOn_segment (T : ℝ) :
    ContinuousOn (uInfinity d J h β) (Set.Icc 0 T) := by
  apply (sideGap_uniform hp T).continuousOn
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
  exact (uTorus_continuous d b hb J h β).continuousOn.congr fun t _ =>
    sideGap_eq d J h β t b hb

theorem uInfinity_continuousOn :
    ContinuousOn (uInfinity d J h β) (Set.Ici 0) := by
  intro t ht
  have h : ContinuousWithinAt (uInfinity d J h β)
      (Set.Ici 0 ∩ Set.Iic (t+1)) t :=
    uInfinity_continuousOn_segment hp _ t ⟨ht,by linarith⟩
  exact h.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))))

end
end IsingStability.Stopped
