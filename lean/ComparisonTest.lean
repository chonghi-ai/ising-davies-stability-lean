import UpgradeDistance
import ScaleThreshold

/-!
# Selection of one successful comparison test

The auxiliary side is chosen before any target size or perturbation.
The factor six keeps the original test available. The shorter radius
also works, by reducing this sufficient test to the maximum test.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def shortSlope (d : ℕ) (H : ℝ) : ℕ :=
  ⌈2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4⌉₊

theorem short_slope_ge (d : ℕ) (H : ℝ) (hH : 0 ≤ H) : 4 ≤ shortSlope d H := by
  have h : (4:ℝ) ≤ (shortSlope d H : ℝ) :=
    (le_add_of_nonneg_left (add_nonneg (by positivity) (reducedRate_pos d H hH).le)).trans
      (Nat.le_ceil _)
  exact_mod_cast h

def comparisonMajorant (d s : ℕ) (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  boxVol d (s*n) * (x + 6 * Real.exp (-(n:ℝ)) + 2 * Real.exp (-α*(n:ℝ)))

theorem comparison_majorant_zero (d s : ℕ) (α : ℝ) (ha : 0 < α) (f : ℕ → ℝ)
    (hf : Tendsto (fun n => boxVol d (s*n) * f n) atTop (𝓝 0)) :
    Tendsto (fun n => comparisonMajorant d s α n (f n)) atTop (𝓝 0) := by
  have h := (hf.add ((exp_box_decay d s 1 zero_lt_one).const_mul 6)).add
    ((exp_box_decay d s α ha).const_mul 2)
  simp only [mul_zero, add_zero, neg_mul, one_mul] at h
  refine h.congr' (.of_forall fun n => ?_)
  simp only [comparisonMajorant, neg_mul]
  ring

theorem comparison_majorant_mono (d s : ℕ) (α : ℝ) (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    comparisonMajorant d s α n x ≤ comparisonMajorant d s α n y :=
  mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left h _) _) (boxVol_pos d _).le

/-- The original finite-size test eventually holds at the original slope. -/
theorem eventual_v2_test (d : ℕ) (J h β κ H : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) :
    let s := originalSlope d κ H
    ∀ᶠ n in atTop, comparisonMajorant d s (dephasingRate d J h β κ) n
      (comparisonGap d s J h β n) ≤ 1/4 := by
  intro s
  have hlim := comparison_majorant_zero d s _ (dephasingRate_pos d J h β κ hk) _
    (equation_56 d J h β κ hJ hβ hk s a q ha hq hb).1
  exact (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).mono fun _ h => h.le

/-- A single witness admits the explicit large-size threshold from the reduced test. -/
def TestWitness (d : ℕ) (J h β κ H : ℝ) : Prop :=
  let s := shortSlope d H
  ∃ n b : ℕ, 1 ≤ n ∧ ∃ hb : 2*s*n+3 ≤ b,
    comparisonMajorant d s (dephasingRate d J h β κ) n
      (uTorus d b (by omega) J h β n) ≤ 1/4

theorem witness_criterion {d : ℕ} (hd : 0 < d) (J h β κ H : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hH : 0 < H)
    (hw : TestWitness d J h β κ H) :
    ∃ n : ℕ, 1 ≤ n ∧ CriterionConclusion d (shortSlope d H*n) J h β κ H n
      (reducedThreshold d (shortSlope d H*n) J h β κ H n) := by
  obtain ⟨n,b,hn,hb,ht⟩ := hw
  let s := shortSlope d H
  have hR : 4 ≤ s*n :=
    (short_slope_ge d H hH.le).trans (Nat.le_mul_of_pos_right s hn)
  have hshort :
      (2 * (d:ℝ) * Real.exp 2 + reducedRate d H + 4) * (n:ℝ) ≤ ((s*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hl : 2*(s*n)+3 ≤ b := by rw [← mul_assoc]; exact hb
  refine ⟨n,hn,finite_size_criterion_max hd (s*n) hl J h β κ hJ hβ hk n (by exact_mod_cast hn)
    H hH hR hshort ?_⟩
  refine reduced_max_test_of_sum d (s*n) n _ _
    (uTorus_mem d b (by omega) J h β n hJ hβ (by positivity)).1 ?_
  refine le_trans ?_ ht
  apply mul_le_mul_of_nonneg_left _ (boxVol_pos _ _).le
  linarith only [Real.exp_pos (-(n:ℝ))]

theorem stability_of_witness {d : ℕ} (hd : 0 < d) (J h β κ H : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hH : 0 < H)
    (hw : TestWitness d J h β κ H) : UniformStability d J h β κ H := by
  obtain ⟨_,_,hc⟩ := witness_criterion hd J h β κ H hJ hβ hk hH hw
  exact hc.uniform

end
end IsingStability.Stopped
