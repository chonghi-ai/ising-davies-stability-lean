import Theorem52
import ClassicalTimeOrder

/-!
# Theorem 5.2 from classical mixing alone

The classical intermediate term in the comparison estimate is twice
the maximum total variation distance over the initial configurations.
The classical polylogarithmic bound implies quantum stability under
every weighted budget. Conversely, a single fixed budget yields quantum
logarithmic mixing, hence classical logarithmic mixing.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def classicalWorstTV (d b : ℕ) (J h β t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : Spin (TorusSite d b) => classicalTV J h β t x)

theorem classical_worst_bound (d b : ℕ) (J h β t C : ℝ) :
    2 * classicalWorstTV d b J h β t ≤ C ↔
      ∀ x : Spin (TorusSite d b), 2 * classicalTV J h β t x ≤ C := by
  simp only [classicalWorstTV, ← le_div_iff₀' (by norm_num : (0:ℝ) < 2),
    Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

theorem uTorus_le_classical (d b : ℕ) (hb : 3 ≤ b) (J h β t : ℝ) :
    uTorus d b hb J h β t ≤ 2 * classicalWorstTV d b J h β t :=
  uTorus_le_twice_tv d b hb J h β t _ ((classical_worst_bound d b J h β t _).mp le_rfl)

theorem classical_worst_le_gibbs (d b : ℕ) (hb : 3 ≤ b) (J h β κ t : ℝ)
    (hk : 0 ≤ κ) (ht : 0 ≤ t) :
    2 * classicalWorstTV d b J h β t ≤ gibbsDistance d b J h β κ t :=
  (classical_worst_bound d b J h β t _).mpr (classical_tv_le_distance J h β hb κ t hk ht)

theorem classical_equation_56 (d : ℕ) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (s : ℕ) (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → classicalQuarterTime d J h β b ≤ polyTime d b a q) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * comparisonGap d s J h β n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * (2 * classicalWorstTV d (2*s*n+3) J h β n))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) *
      (1/2:ℝ)^⌊(n:ℝ)/polyTime d (2*s*n+3) a q⌋₊) atTop (𝓝 0) := by
  let u := fun n : ℕ => polyTime d (2*s*n+3) a q
  have hp (n : ℕ) : 0 < u n := polyTime_pos _ _ _ _ (by omega) ha
  have ho := polyTime_slow d s a q ha hq
  have hf := floor_box_decay d s u (.of_forall hp) ho
  have hl (n : ℕ) : 3 ≤ 2*s*n+3 := by omega
  have hlo (n : ℕ) : 0 ≤ boxVol d (s*n) * comparisonGap d s J h β n :=
    mul_nonneg (boxVol_pos _ _).le (uTorus_mem d _ (hl n) J h β n hJ hβ (by positivity)).1
  have hmid (n : ℕ) : boxVol d (s*n) * comparisonGap d s J h β n ≤
      boxVol d (s*n) * (2 * classicalWorstTV d (2*s*n+3) J h β n) :=
    mul_le_mul_of_nonneg_left (uTorus_le_classical d _ (hl n) J h β n) (boxVol_pos _ _).le
  have hup : ∀ᶠ n : ℕ in atTop,
      boxVol d (s*n) * (2 * classicalWorstTV d (2*s*n+3) J h β n) ≤
        boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊ := by
    filter_upwards [slow_eventually_le u (.of_forall hp) ho] with n hn
    apply mul_le_mul_of_nonneg_left _ (boxVol_pos _ _).le
    exact (classical_worst_bound _ _ _ _ _ _ _).mpr
      (classical_tv_floor J h β (hl n) hJ hβ (u n) (hp n) (hb _ (hl n)) n hn)
  exact ⟨squeeze_zero' (.of_forall hlo) (hup.mono fun n hn => (hmid n).trans hn) hf,
    squeeze_zero' (.of_forall fun n => (hlo n).trans (hmid n)) hup hf, hf⟩

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hJ hβ hk

theorem classical_upgrade_witness (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → classicalQuarterTime d J h β b ≤ polyTime d b a q)
    (H : ℝ) : TestWitness d J h β κ H := by
  let s := shortSlope d H
  have hlim := comparison_majorant_zero d s _ (dephasingRate_pos d J h β κ hk) _
    (classical_equation_56 d J h β hJ hβ s a q ha hq hb).1
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and hev).exists
  exact ⟨n,2*s*n+3,hn,le_rfl,le_of_lt ht⟩

include hd

theorem stability_of_classical_polylog (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → classicalQuarterTime d J h β b ≤ polyTime d b a q) :
    StableForAllBudgets d J h β κ := by
  intro H hH
  exact stability_of_witness hd J h β κ H hJ hβ hk hH
    (classical_upgrade_witness J h β κ hJ hβ hk a q ha hq hb H)

theorem classical_log_iff_stable :
    HasLogTime d (classicalQuarterTime d J h β) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨a,ha,hb⟩
    exact stability_of_classical_polylog hd J h β κ hJ hβ hk a 1 ha zero_lt_one hb
  · intro hs
    obtain ⟨a,ha,hb⟩ := (log_mixing_iff_stable hd J h β κ hJ hβ hk).mpr hs
    exact ⟨a,ha,fun b hl => (classical_time_le_gibbs d b hl J h β κ hJ hβ hk).trans (hb b hl)⟩

theorem classical_polylog_iff_stable :
    HasPolyTime d (classicalQuarterTime d J h β) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨a,q,ha,hq,hb⟩
    exact stability_of_classical_polylog hd J h β κ hJ hβ hk a q ha hq hb
  · intro hs
    obtain ⟨a,ha,hb⟩ := (classical_log_iff_stable hd J h β κ hJ hβ hk).mpr hs
    exact ⟨a,1,ha,zero_lt_one,hb⟩

end
end IsingStability.Stopped
