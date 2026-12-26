import Theorem52
import SideScale

/-!
# Comparison tori along an unbounded sequence

Only the times n of the test are required to be integers. At each such
time any comparison side b ≥ 2 s n + 3 can be used. A time envelope
on all integers controls the bound along the selected subsequence.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def GoodSides (s : ℕ) (τ u : ℕ → ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ b : ℕ, 2*s*n+3 ≤ b ∧ τ b ≤ u n

def comparisonTime (w : ℝ) (n : ℕ) : ℝ := w * (n:ℝ) / Real.log (n:ℝ)

theorem comparison_time_budget (w : ℝ) (hw : 0 < w) :
    (∀ᶠ n in atTop, 0 < comparisonTime w n) ∧
    (∀ᶠ n in atTop, comparisonTime w n * Real.log (n:ℝ) / (n:ℝ) ≤ w) := by
  apply Filter.eventually_and.mp
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans h
  have hl := Real.log_pos h
  unfold comparisonTime
  exact ⟨by positivity, by rw [div_mul_cancel₀ _ hl.ne', mul_div_cancel_right₀ _ hp.ne']⟩

theorem good_sides_of_frequent (s : ℕ) (hs : 0 < s) (τ : ℕ → ℝ)
    (hp : ∀ b, 3 ≤ b → 0 < τ b) (r w : ℝ) (hr : 0 < r) (hw : 2 * (s:ℝ) * r < w)
    (hf : ∃ᶠ b : ℕ in atTop, τ b * Real.log (b:ℝ) / (b:ℝ) ≤ r) :
    GoodSides s τ (comparisonTime w) := by
  have hfreq := frequent_side_scale s hs τ ((eventually_ge_atTop 3).mono hp) r w hr hw hf
  refine (hfreq.and_eventually (eventually_gt_atTop (1:ℕ))).mono ?_
  rintro n ⟨⟨b,hb,_,hu⟩,hn⟩
  have h1 : 1 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨b,hb,(le_div_iff₀ (Real.log_pos h1)).mpr ((div_le_iff₀ (zero_lt_one.trans h1)).mp hu)⟩

variable {d : ℕ} (J h β κ H : ℝ) (hk : 0 ≤ κ)
  (τ : ℕ → ℝ) (hτ : HeatDecay d J h β τ)

include hk hτ in
theorem witness_on_good_sides (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (ht : ∀ᶠ n : ℕ in atTop, u n ≤ (n:ℝ))
    (hf : Tendsto (fun n : ℕ => boxVol d (shortSlope d H*n) *
      (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0))
    (hs : GoodSides (shortSlope d H) τ u) : TestWitness d J h β κ H := by
  let s := shortSlope d H
  have hz := comparison_majorant_zero d s _ (dephasingRate_pos d J h β κ hk)
    (fun n => (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) hf
  have he := hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨n,⟨b,hb,hu⟩,hn,hp',ht',he'⟩ :=
    (Filter.Frequently.and_eventually hs ((eventually_ge_atTop (1:ℕ)).and
      (hp.and (ht.and he)))).exists
  exact ⟨n,b,hn,hb,(comparison_majorant_mono _ _ _ _ (hτ.bound b (by omega)
    _ hp' hu n ht')).trans he'.le⟩

include hk hτ in
theorem witness_of_gap (hH : 0 < H) (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (hgap : Tendsto (fun n : ℕ => Real.log 2 * (n:ℝ) / u n -
      (d:ℝ) * Real.log (n:ℝ)) atTop atTop)
    (hs : GoodSides (shortSlope d H) τ u) : TestWitness d J h β κ H :=
  witness_on_good_sides J h β κ H hk τ hτ u hp (gap_eventually_le d u hp hgap)
    ((floor_box_decay_iff d _ (le_trans (by decide : 1 ≤ 4) (short_slope_ge d H hH.le))
      u hp).mpr hgap) hs

include hk hτ in
theorem witness_of_slow_sequence (u : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < u n)
    (ho : Tendsto (fun n : ℕ => u n * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0))
    (hs : GoodSides (shortSlope d H) τ u) : TestWitness d J h β κ H :=
  witness_on_good_sides J h β κ H hk τ hτ u hp (slow_eventually_le u hp ho)
    (floor_box_decay d _ u hp ho) hs

include hk hτ in
theorem witness_of_frequent_sides (hd : 0 < d) (hH : 0 < H) (r : ℝ) (hr : 0 < r)
    (hmargin : 2 * (shortSlope d H : ℝ) * (d:ℝ) * r < Real.log 2)
    (hf : ∃ᶠ b : ℕ in atTop, τ b * Real.log (b:ℝ) / (b:ℝ) ≤ r) :
    TestWitness d J h β κ H := by
  let s := shortSlope d H
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 4) (short_slope_ge d H hH.le)
  have hcrit : 2 * (s:ℝ) * r < Real.log 2 / d := by
    rw [lt_div_iff₀ hdp, mul_right_comm]
    exact hmargin
  obtain ⟨w,hlo,hhi⟩ := exists_between hcrit
  have hw : 0 < w := lt_trans (by positivity) hlo
  obtain ⟨hp,hb⟩ := comparison_time_budget w hw
  have hwd := (lt_div_iff₀ hdp).mp hhi
  rw [mul_comm] at hwd
  exact witness_on_good_sides J h β κ H hk τ hτ (comparisonTime w) hp
    (margin_eventually_le _ _ hb) (floor_box_decay_of_margin d s _ hp w hw hwd hb)
    (good_sides_of_frequent s hs τ hτ.positive r w hr hlo hf)

end
end IsingStability.Stopped
