import Plus27Region

/-! # Every finite shell at criticality carries a positive free correlation mass -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open Filter Topology

variable {d : ℕ} {J β βc K W : ℝ}

/-- Uniform finite-shell lower bounds, at a fixed reference coupling. -/
def Charged (d : ℕ) (K W : ℝ) :=
  ∀ r : ℕ, 1 ≤ W * ∑ z ∈ shell d r, finiteCorr K (cube d (r+1)) 0 z

theorem charged_pos (hK : 0 ≤ K) (h : Charged d K W) : 0 < W :=
  pos_of_mul_pos_left (zero_lt_one.trans_le (h 0))
    (Finset.sum_nonneg fun _ _ => finiteCorr_nonneg hK _ _ _)

theorem zero_corr (K : ℝ) (r : ℕ) :
    finiteCorr K (cube d r) 0 0 = 1 := by
  have hz : (0 : PhaseSite d) ∈ cube d r := (cube_mem _).mpr fun i => by simp
  rw [finiteCorr_mem K hz hz,pair,div_eq_iff
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne',one_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : x ⟨0,hz⟩ <;> simp [spinSign]

theorem shell_mass (hK : 0 ≤ K) (h : Charged d K W) (R : ℕ) :
    1 + (R:ℝ)/W ≤ ∑ z ∈ cube d R, finiteCorr K (cube d R) 0 z := by
  induction R with
  | zero =>
    rw [Nat.cast_zero,zero_div,add_zero]
    refine (zero_corr (d := d) K 0).symm.le.trans (Finset.single_le_sum
      (f := finiteCorr K (cube d 0) 0) (fun z _ => finiteCorr_nonneg hK _ 0 z) ?_)
    exact (cube_mem _).mpr fun _ => by simp
  | succ r ih =>
    have hi : cube d r ⊆ cube d (r+1) := by
      intro z hz
      exact (cube_mem _).mpr fun j => ((cube_mem _).mp hz j).trans (by omega)
    have hs := ih.trans (Finset.sum_le_sum fun z _ => finiteCorr_mono hK 0 z hi)
    have hr : 1 / W ≤ ∑ z ∈ shell d r, finiteCorr K (cube d (r+1)) 0 z := by
      rw [div_le_iff₀ (charged_pos hK h),mul_comm]
      exact h r
    rw [shell,Finset.sum_sdiff_eq_sub hi] at hr
    rw [Nat.cast_succ,add_div]
    linarith only [hs,hr]

end Susc.Free.SL
end
end IsingStability.Stopped
