import FrozenLimit
import InfluenceFrozen
import HeatOrder

/-! # Spin means at positive time and at equilibrium -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
variable (c : ↥I)
def thinMean : ℝ := ∑ x, frozenGibbs J h β I τ x * spinObs c x

theorem thinMean_mem : thinMean J h β I τ c ∈ Set.Icc (-1:ℝ) 1 := by
  have hs (x : Spin ↥I) : |spinObs c x| = 1 := by
    unfold spinObs
    cases x c <;> norm_num [spinSign]
  apply abs_le.mp
  unfold thinMean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,hs,mul_one,abs_of_nonneg (frozenGibbs_nonneg J h β I τ _)]
  exact (frozenGibbs_sum _ _ _ _ _).le

theorem thinMean_limit (hl : 3 ≤ L) (b : Bool) :
    Tendsto (fun t => evolveAt (heatQ (frozenProb J h β I τ)) t (spinObs c) (fun _ => b))
      atTop (𝓝 (thinMean J h β I τ c)) := by
  simp only [frozenKernel_test]
  exact tendsto_finsetSum Finset.univ fun x _ =>
    (frozenKernel_limit hl J h β I τ (fun _ => b) x).mul_const _

theorem thinMean_le_top (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    thinMean J h β I τ c ≤
      evolveAt (heatQ (frozenProb J h β I τ)) t (spinObs c) (fun _ => true) := by
  have hmono := heat_order (frozenProb J h β I τ) (frozenProb_mem _ _ _ _ _)
    (frozenProb_mono J h β hJ hb I τ) t ht (spinObs c) (fun _ _ hxy => spinSign_mono (hxy c))
  unfold thinMean
  rw [← frozenGibbs_stationary hl J h β I τ t (spinObs c)]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun x _ => mul_le_mul_of_nonneg_left
    (hmono (show x ≤ (fun _ => true) from fun _ => Bool.le_true _))
    (frozenGibbs_nonneg J h β I τ x)) ?_
  rw [← Finset.sum_mul, frozenGibbs_sum, one_mul]

theorem thinMean_tv (t : ℝ) (x : Spin ↥I) :
    |evolveAt (heatQ (frozenProb J h β I τ)) t (spinObs c) x - thinMean J h β I τ c| ≤
      2 * frozenTV J h β I τ t x := by
  rw [frozenKernel_test,thinMean,← Finset.sum_sub_distrib,frozenTV,
    mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have he : |spinObs c y| = 1 := by
    unfold spinObs
    cases y c <;> norm_num [spinSign]
  rw [← sub_mul,abs_mul,he,mul_one]

end
end IsingStability.Stopped

