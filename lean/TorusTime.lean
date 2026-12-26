import Theorem51
import MixingTimeDecay

/-!
# Consequences for mixing times

The convergence of the unperturbed Gibbs flow removes the nonemptiness
condition on admissible times for every positive tolerance. This gives
the time iteration used at the beginning of the proof of Theorem 5.2.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem original_prefactor {d R : ℕ} {J h β κ H T ε₀ : ℝ}
    (test : CriterionConclusion d R J h β κ H T ε₀) (m : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T)
    (L : ℕ) (hl : 2*R+3 ≤ L) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ ε₀) :
    AllPerturbations d L J h β κ ε H
      (8 * Real.exp (m*T) * ((L^d : ℕ) : ℝ)) (Real.log 2 / T) := by
  have h8 : (8:ℝ) ≤ 8 * Real.exp (m*T) :=
    le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (mul_nonneg hm hT))
  exact allPerturbations_mono d L J h β κ ε H (by positivity : 0 ≤ 8 * ((L^d : ℕ) : ℝ))
    (mul_le_mul_of_nonneg_right h8 (by positivity)) le_rfl (test.large L hl ε he he')

variable {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hl hJ hβ hk

theorem gibbs_time_exists (a : ℝ) (ha : 0 < a) :
    ∃ s : ℝ, 0 ≤ s ∧
      mixingDistance (flowLinear (referenceGen d L J h β κ))
        (replacement (torusGibbs d L J h β)) s ≤ a := by
  have hlim := (gibbs_convergence (d := d) hl J h β κ hJ hβ hk).2.2
  obtain ⟨t,ht,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and (hlim.eventually (gt_mem_nhds ha))).exists
  exact ⟨t,ht,le_of_lt hb⟩

theorem gibbs_time_decay (T : ℝ) (hT : 0 < T)
    (hb : mixingTime (referenceGen d L J h β κ) (torusGibbs d L J h β) (1/2) ≤ T)
    (t : ℝ) (ht : T ≤ t) :
    let D := mixingDistance (flowLinear (referenceGen d L J h β κ))
      (replacement (torusGibbs d L J h β))
    D t ≤ (1/2:ℝ)^⌊t/T⌋₊ ∧ D t < 2 * Real.exp (-(Real.log 2 / T)*t) :=
  mixingDistance_half_decay _ (zero_gen_gkls J h β κ hk) _ (gibbs_stationary hl J h β κ hk)
    T hT (gibbs_time_exists hl J h β κ hJ hβ hk _ (by norm_num)) hb t ht

end
end IsingStability.Stopped
