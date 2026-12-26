import BDPinningWeight
import MixingResult

/-! # Convergence to a frozen law under diverging exterior fields -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
open scoped Classical
variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem bd_mismatch_zero (y : Spin ↥I) : bdMismatch I τ (bdLift I τ y) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ite_eq_left ?_
  by_cases hi : i.val ∈ I
  · exact .inl hi
  exact .inr (supportPatch_neg _ τ y i.val hi).symm

theorem bd_mismatch_pos (x : Spin ↥(bdAll d L)) (hne : bdLift I τ (bdRestrict I x) ≠ x) :
    0 < bdMismatch I τ x := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have hp : ¬ (k.val ∈ I ∨ τ k.val = x k) := by
    by_cases hi : k.val ∈ I
    · exact (hk (supportPatch_pos (fun k => k ∈ I) τ (bdRestrict I x) k.val hi)).elim
    exact fun h => hk ((supportPatch_neg _ τ (bdRestrict I x) k.val hi).trans
      (h.resolve_left hi))
  unfold bdMismatch
  refine Finset.sum_pos' (fun i _ => ?_) ⟨k,Finset.mem_univ _,by rw [ite_eq_right hp]; exact zero_lt_one⟩
  split <;> norm_num

set_option maxHeartbeats 400000 in
theorem bdPin_weight_limit (F : Spin ↥I → ℝ) :
    Tendsto (fun n : ℕ => ∑ x, Real.exp (bdPenalized J h β I τ n x) * F (bdRestrict I x))
      atTop (𝓝 (∑ y, Real.exp (-β * frozenEnergy J h I τ y) * F y)) := by
  let good := fun x => bdLift I τ (bdRestrict I x) = x
  let f := fun y => Real.exp (-β * frozenEnergy J h I τ y) * F y
  let v := fun x => if good x then f (bdRestrict I x) else 0
  have he : ∑ x, v x = ∑ y, f y := by
    unfold v
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => bdRestrict I x) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro x hx y hy hxy
      exact (show bdLift I τ (bdRestrict I x) = x from (Finset.mem_filter.mp hx).2).symm.trans
        ((congrArg (bdLift I τ) hxy).trans (Finset.mem_filter.mp hy).2)
    intro y _
    exact ⟨bdLift I τ y, by simp [good,bdRestrict_lift], bdRestrict_lift I τ y⟩
  change Tendsto _ _ (𝓝 (∑ y, f y))
  rw [← he]
  refine tendsto_finsetSum Finset.univ fun x _ => ?_
  by_cases hgood : good x
  · have hm : bdMismatch I τ x = 0 := by
      exact (congrArg (bdMismatch I τ) hgood).symm.trans (bd_mismatch_zero I τ _)
    have hx : graphEnergy torusNbr J h (bdForget x) =
        frozenEnergy J h I τ (bdRestrict I x) := by
      unfold frozenEnergy
      apply congrArg (graphEnergy torusNbr J h)
      funext k
      exact (congrFun (show bdLift I τ (bdRestrict I x) = x from hgood) ⟨k,Finset.mem_univ _⟩).symm
    simp only [v,hgood,↓reduceIte,f,bdPenalized,hm,zero_mul,sub_zero,hx]
    exact tendsto_const_nhds
  · have ht := ((decay_limit (Real.exp (-β * graphEnergy torusNbr J h (bdForget x)))
      _ (bd_mismatch_pos I τ x hgood)).comp tendsto_natCast_atTop_atTop).mul_const
      (F (bdRestrict I x))
    simpa only [v,hgood,↓reduceIte,bdPenalized, sub_eq_add_neg, neg_mul,Real.exp_add,
      Function.comp_apply,zero_mul] using ht

theorem bdPin_expectation (hJ : 0 ≤ J) (F : Spin ↥I → ℝ) :
    Tendsto (fun n : ℕ => ∑ x, bdPinLaw J h β I τ n x * F (bdRestrict I x))
      atTop (𝓝 (∑ y, frozenGibbs J h β I τ y * F y)) := by
  have hd : Tendsto (fun n : ℕ => ∑ x, Real.exp (bdPenalized J h β I τ n x))
      atTop (𝓝 (frozenPartition J h β I τ)) := by
    simpa only [frozenPartition,mul_one] using bdPin_weight_limit J h β I τ (fun _ => 1)
  simp only [bdPinLaw_penalty J h β I τ hJ,bdNormalize,frozenGibbs,div_mul_eq_mul_div,
    ← Finset.sum_div]
  exact (bdPin_weight_limit J h β I τ F).div hd (frozenPartition_pos J h β I τ).ne'

end
end IsingStability.Stopped

