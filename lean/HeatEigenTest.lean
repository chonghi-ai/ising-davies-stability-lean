import HeatEigen

/-! A single extremal basis state witnesses the lower bounds at every time. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J h β r : ℝ) (hr : 0 < r)
    (f : Spin (TorusSite d L) → ℝ) (hf : f ≠ 0)
    (he : heatQ (torusProb J h β) f = (-r) • f)
include hf he

theorem heat_eigen_normalize :
    ∃ (g : Spin (TorusSite d L) → ℝ) (x : Spin (TorusSite d L)),
      heatQ (torusProb J h β) g = (-r) • g ∧ (∀ y, |g y| ≤ 1) ∧ |g x| = 1 := by
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun y => |f y|) Finset.univ_nonempty
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hf
  have hp : 0 < |f x| := (abs_pos.mpr hz).trans_le (hx z (Finset.mem_univ z))
  refine ⟨|f x|⁻¹ • f,x,?_,?_,?_⟩
  · rw [map_smul,he,smul_comm]
  · intro y
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left (hx y (Finset.mem_univ y)) (inv_pos.mpr hp).le).trans
      (inv_mul_cancel₀ hp.ne').le
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

include hl hr

theorem heat_eigen_witness :
    ∃ x : Spin (TorusSite d L), ∀ t : ℝ, 0 ≤ t →
      Real.exp (-r*t) ≤ 2 * classicalTV J h β t x ∧
      ∀ κ : ℝ, 0 ≤ κ → Real.exp (-r*t) ≤ gibbsDistance d L J h β κ t := by
  obtain ⟨g,x,hg,hb,hx⟩ := heat_eigen_normalize J h β r f hf he
  refine ⟨x,fun t ht => ?_⟩
  have ha := heat_eigen_evolve J h β r g hg t
  have hm := heat_eigen_mean_zero J h β r g hg hl hr
  constructor
  · simpa only [hm,ha,sub_zero,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (Real.exp_pos _),hx,mul_one] using classical_tv_test J h β t g 1 hb x
  · intro κ hk
    simpa only [gibbsDistance,hm,ha,sub_zero,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (Real.exp_pos _),hx,mul_one] using heat_test_bound hl J h β κ t hk ht g hb x

theorem gibbs_distance_ge_eigen (κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t) :
    Real.exp (-r*t) ≤ gibbsDistance d L J h β κ t := by
  obtain ⟨_,hx⟩ := heat_eigen_witness hl J h β r hr f hf he
  exact (hx t ht).2 κ hk

end
end IsingStability.Stopped

