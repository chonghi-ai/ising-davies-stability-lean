import SuscBlock

/-! # A second calculation of the single-site slack, allowing signed test vectors -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def linearSpin (w : TorusSite d L → ℝ) (x : Spin (TorusSite d L)) :=
  ∑ i, w i * spinSign (x i)

theorem linear_mean (w : TorusSite d L → ℝ) :
    ∑ x, gibbsProb J 0 β x * linearSpin w x = 0 := by
  have he := Equiv.sum_comp (invert d L) (fun x => gibbsProb J 0 β x * linearSpin w x)
  simp only [invert_gibbs,linearSpin,invert_sign,mul_neg,Finset.sum_neg_distrib] at he ⊢
  linarith

theorem linear_jump (w : TorusSite d L → ℝ) (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    (linearSpin w (fullFlip i x) - linearSpin w x)^2 = (w i)^2 * 4 := by
  rw [linearSpin,linearSpin,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [← mul_sub,mul_pow]
    change _ * (spinSign (Function.update x i (!(x i)) i) - spinSign (x i))^2 = _
    rw [Function.update_self]
    cases x i <;> norm_num [spinSign]
  · intro k _ hk
    exact sub_eq_zero.mpr (congrArg (fun t => w k * spinSign t) (Function.update_of_ne hk _ _))
  · simp

include hl

theorem paired_variance (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    (gibbsProb J 0 β x + gibbsProb J 0 β (fullFlip i x)) * (1 - (tilt J β i x)^2) =
      4 * edge J β i x := by
  have he := edge_flip hl J β i x
  unfold edge at he ⊢
  have ha : torusLoss J 0 i (fullFlip i x) = -torusLoss J 0 i x := by
    rw [torusLoss_eq_energy_diff hl,torusLoss_eq_energy_diff hl,fullFlip_involutive]
    ring
  rw [ha,isingRate_neg] at he
  unfold tilt
  linear_combination (4 * isingRate β (torusLoss J 0 i x)) * he

theorem site_variance (i : TorusSite d L) :
    ∑ x, gibbsProb J 0 β x * (1 - (tilt J β i x)^2) = ∑ x, 2 * edge J β i x := by
  let f (x : Spin (TorusSite d L)) := gibbsProb J 0 β x * (1 - (tilt J β i x)^2)
  have hp (x : Spin (TorusSite d L)) : f x + f (fullFlip i x) = 4 * edge J β i x := by
    have hs : (tilt J β i (fullFlip i x))^2 = (tilt J β i x)^2 := by
      have ha : torusLoss J 0 i (fullFlip i x) = -torusLoss J 0 i x := by
        rw [torusLoss_eq_energy_diff hl,torusLoss_eq_energy_diff hl,fullFlip_involutive]
        ring
      rw [tilt,tilt,ha,isingRate_neg]
      ring
    unfold f
    rw [hs,← add_mul,paired_variance hl]
  change (∑ x, f x) = _
  calc
    _ = (∑ x, (f x + f (fullFlip i x)) / 2) := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp]
      ring
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [hp]; ring

end Susc
end
end IsingStability.Stopped
