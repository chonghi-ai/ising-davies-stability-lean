import CoverScaleLine

/-! # Inverting a cover bound for a prescribed perturbation budget -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


theorem cover_budget_iff (A B : ℝ) (ha : 0 < A) :
    A * B < 1/2 ↔ B < (2*A)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (show 0 < 2*A by positivity)]
  constructor <;> intro hlt <;> linarith

theorem cover_window_iff (d : ℕ) (C J h β ε ν : ℝ) (hc : C < 1)
    (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε*ν) :
    coverBudget d J h β ε ν < C ↔ ε*ν < C ∧
      β ∈ Set.Ico 0 (Real.artanh ((C - ε*ν)/(↑(2*d+1) : ℝ)) /
        (2*(d:ℝ)*J+|h|)) := by
  have hi : 1 ≤ (↑(2*d+1) : ℝ) := by exact_mod_cast (show 1 ≤ 2*d+1 by omega)
  have hp := zero_lt_one.trans_le hi
  rw [coverBudget]
  by_cases ht : ε*ν < C
  · have hy : (C - ε*ν)/(↑(2*d+1) : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by
      refine ⟨div_pos (sub_pos.mpr ht) hp,(div_lt_iff₀ hp).mpr ?_⟩
      linarith only [he, hi, hc]
    rw [and_iff_right ht,Set.mem_Ico,and_iff_right hb,lt_div_iff₀ (by positivity),
      ← cover_tanh_lt _ _ hy,lt_div_iff₀ hp]
    constructor <;> intro hlt <;> linarith
  have hu : 0 ≤ (↑(2*d+1) : ℝ) * Real.tanh (β*(2*(d:ℝ)*J + |h|)) :=
    mul_nonneg hp.le (influence_tanh_nonneg (by positivity))
  exact iff_of_false (fun hlt => ht (by linarith)) (fun h => ht h.1)

theorem cover_cap_mem (d k : ℕ) (x : ℝ) (hx : 3/4 ≤ x) :
    (2 * (8*x * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k)))⁻¹ ∈ Set.Ioo (0:ℝ) 1 := by
  have hd : 1 ≤ (↑(2*d+1) : ℝ) := by exact_mod_cast (show 1 ≤ 2*d+1 by omega)
  have hk : 1 ≤ (↑(max (2*d+1) k) : ℝ) :=
    hd.trans (by exact_mod_cast (le_max_left (2*d+1) k))
  have hu : 0 < x := by linarith
  have h : 1 < 2*(8*x * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k)) := by
    have he : 1 < 8*x * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) := (show 1 < 8*x by linarith).trans_le ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hd)).trans (le_mul_of_one_le_right (by positivity) hk))
    linarith only [he]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),inv_lt_one_of_one_lt₀ h⟩

theorem coverCriterion_delta (d k : ℕ) (J h β ε ν : ℝ) (hn : 0 < ν) :
    coverCriterion d k J h β ε ν ↔
    ε < ((2*coverFactor d k)⁻¹ - (↑(2*d+1) : ℝ) * Real.tanh (β*(2*(d:ℝ)*J + |h|))) / ν := by
  rw [coverCriterion, cover_budget_iff _ _ (coverFactor_pos d k),coverBudget,
    lt_div_iff₀ hn,lt_sub_iff_add_lt,add_comm]

theorem coverCriterion_window (d k : ℕ) (J h β ε ν : ℝ)
    (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε*ν) :
    let C := (2*coverFactor d k)⁻¹
    coverCriterion d k J h β ε ν ↔ ε*ν < C ∧
      β ∈ Set.Ico 0 (Real.artanh ((C - ε*ν)/(↑(2*d+1) : ℝ)) / (2*(d:ℝ)*J+|h|)) := by
  have hl : (3:ℝ)/4 ≤ Real.log 5 :=
    (show (3:ℝ)/4 ≤ 1 - (5:ℝ)⁻¹ by norm_num).trans (Real.one_sub_inv_le_log_of_pos (by norm_num))
  dsimp only
  rw [coverCriterion, cover_budget_iff _ _ (coverFactor_pos d k)]
  exact cover_window_iff d _ J h β ε ν (cover_cap_mem d k _ hl).2 hd hJ hb he

end
end IsingStability.Stopped
