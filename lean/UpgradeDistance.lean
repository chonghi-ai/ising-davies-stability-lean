import HeatDistance
import PolylogScale
import ScaleDecay

/-!
# The comparison scale in (5.6)

The time is a real-valued upper bound on the Gibbs half-mixing time.
The observation time is an integer. All three terms in (5.6) are
tracked on the same comparison torus.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def gibbsHalfTime (d : ℕ) (J h β κ : ℝ) (b : ℕ) : ℝ :=
  mixingTime (referenceGen d b J h β κ) (torusGibbs d b J h β) (1/2)

def gibbsDistance (d b : ℕ) (J h β κ t : ℝ) : ℝ :=
  mixingDistance (flowLinear (referenceGen d b J h β κ)) (replacement (torusGibbs d b J h β)) t

def comparisonGap (d s : ℕ) (J h β : ℝ) (n : ℕ) : ℝ :=
  uTorus d (2*s*n+3) (by omega) J h β n

/-- Both quantum half distance and classical quarter TV give this estimate. -/
structure HeatDecay (d : ℕ) (J h β : ℝ) (τ : ℕ → ℝ) : Prop where
  positive : ∀ b, 3 ≤ b → 0 < τ b
  bound : ∀ b (hb : 3 ≤ b) (T : ℝ), 0 < T → τ b ≤ T → ∀ t : ℝ, T ≤ t →
    uTorus d b hb J h β t ≤ (1/2:ℝ)^⌊t/T⌋₊

variable (d : ℕ) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
include hJ hβ hk

theorem gibbs_half_pos (b : ℕ) (hb : 3 ≤ b) : 0 < gibbsHalfTime d J h β κ b := by
  have he := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J h β κ hk) _
    (gibbs_stationary hb J h β κ hk) (1/2)
    (gibbs_time_exists (d := d) hb J h β κ hJ hβ hk _ (by norm_num))
    (gibbsHalfTime d J h β κ b) le_rfl
  refine lt_of_le_of_ne he.1 fun hu => ?_
  have h0 := he.2
  rw [← hu] at h0
  have hbad := (uTorus_le_distance d b hb J h β κ 0 hk le_rfl).trans h0
  rw [uTorus_zero] at hbad
  norm_num at hbad

theorem quantum_heat_decay : HeatDecay d J h β (gibbsHalfTime d J h β κ) where
  positive := gibbs_half_pos d J h β κ hJ hβ hk
  bound b hb T hT ht t hu := (uTorus_le_distance d b hb J h β κ t hk (hT.le.trans hu)).trans
    (gibbs_time_decay hb J h β κ hJ hβ hk T hT ht t hu).1

theorem upgrade_sandwich (s n : ℕ) (T : ℝ) (hT : 0 < T)
    (hb : gibbsHalfTime d J h β κ (2*s*n+3) ≤ T) (ht : T ≤ (n:ℝ)) :
    0 ≤ boxVol d (s*n) * comparisonGap d s J h β n ∧
    boxVol d (s*n) * comparisonGap d s J h β n ≤
      boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n ∧
    boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n ≤
      boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/T⌋₊ := by
  have hv := (boxVol_pos d (s*n)).le
  have hl : 3 ≤ 2*s*n+3 := by omega
  exact ⟨mul_nonneg hv (uTorus_mem d _ hl J h β n hJ hβ (by positivity)).1,
    mul_le_mul_of_nonneg_left (uTorus_le_distance d _ hl J h β κ n hk (by positivity)) hv,
    mul_le_mul_of_nonneg_left (gibbs_time_decay hl J h β κ hJ hβ hk T hT hb n ht).1 hv⟩

theorem upgrade_limits (s : ℕ) (u : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, gibbsHalfTime d J h β κ (2*s*n+3) ≤ u n)
    (ho : Tendsto (fun n : ℕ => u n * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * comparisonGap d s J h β n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0) := by
  have hp : ∀ᶠ n in atTop, 0 < u n :=
    hb.mono fun n hn => (gibbs_half_pos d J h β κ hJ hβ hk _ (by omega)).trans_le hn
  have hf := floor_box_decay d s u hp ho
  have he := ((hp.and hb).and (slow_eventually_le u hp ho)).mono fun n h' =>
    upgrade_sandwich d J h β κ hJ hβ hk s n (u n) h'.1.1 h'.1.2 h'.2
  exact ⟨squeeze_zero' (he.mono fun _ h' => h'.1)
      (he.mono fun _ h' => h'.2.1.trans h'.2.2) hf,
    squeeze_zero' (he.mono fun _ h' => h'.1.trans h'.2.1) (he.mono fun _ h' => h'.2.2) hf, hf⟩

theorem equation_56 (s : ℕ) (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * comparisonGap d s J h β n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) *
      (1/2:ℝ)^⌊(n:ℝ)/polyTime d (2*s*n+3) a q⌋₊) atTop (𝓝 0) :=
  upgrade_limits d J h β κ hJ hβ hk s _ (.of_forall fun n => hb _ (by omega))
    (polyTime_slow d s a q ha hq)

end
end IsingStability.Stopped
