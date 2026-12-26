import Censor31Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

theorem pair_comm (u f : Obs d L) : pair J h β u f = pair J h β f u :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem flip_formula (i : TorusSite d L) (f : Obs d L) (x : Spin (TorusSite d L)) :
    refresh J h β i f x - f x =
      isingRate β (torusLoss J h i x) * (f (fullFlip i x) - f x) := by
  rw [refresh, torusLoss, isingRate_loss, weigh, torusProb]
  have hu : Function.update x i (x i) = x := Function.update_eq_self _ _
  change _ = _ * (f (Function.update x i (!(x i))) - f x)
  cases hi : x i <;> rw [hi] at hu <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hu, smul_eq_mul] <;> ring

theorem balance (hl : 3 ≤ L) (i : TorusSite d L) (u f : Obs d L) :
    2 * (pair J h β u f - pair J h β u (refresh J h β i f)) =
      ∑ x, gibbsProb J h β x * isingRate β (torusLoss J h i x) *
        ((u (fullFlip i x) - u x) * (f (fullFlip i x) - f x)) := by
  let g := fun x => gibbsProb J h β x * u x * (f x - refresh J h β i f x)
  have hg : pair J h β u f - pair J h β u (refresh J h β i f) = ∑ x, g x := by
    simp only [pair,g,mul_sub,Finset.sum_sub_distrib]
  rw [hg, two_mul]
  conv_lhs => rhs; rw [← (fullFlip i).sum_comp g]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold g
  simp only [← neg_sub (refresh J h β i f _) (f _), flip_formula, fullFlip_involutive i x]
  have he := congrArg (fun a : ℝ => a * u (fullFlip i x) * (f x - f (fullFlip i x)))
    (gibbs_balance hl J h β i x)
  linear_combination he

theorem adjoint (hl : 3 ≤ L) (i : TorusSite d L) (u f : Obs d L) :
    pair J h β u (refresh J h β i f) = pair J h β (refresh J h β i u) f := by
  have h₁ := balance J h β hl i u f
  have h₂ := balance J h β hl i f u
  simp only [mul_comm (f (fullFlip i _) - f _), pair_comm J h β f u,
    pair_comm J h β f (refresh J h β i u)] at h₂
  linarith only [h₁,h₂]

theorem single (hl : 3 ≤ L) (i : TorusSite d L) {u f : Obs d L}
    (hu : Monotone u) (hf : Monotone f) :
    pair J h β u (refresh J h β i f) ≤ pair J h β u f := by
  suffices hz : 0 ≤ 2 * (pair J h β u f - pair J h β u (refresh J h β i f)) by linarith
  rw [balance J h β hl]
  refine Finset.sum_nonneg fun x _ => mul_nonneg
    (mul_pos (gibbsProb_pos _ _ _ _) (isingRate_pos _ _)).le ?_
  have hc : fullFlip i x ≤ x ∨ x ≤ fullFlip i x := by
    rcases le_total (!(x i)) (x i) with he|he
    · left
      intro j
      by_cases hj : j = i
      · subst j
        simpa [fullFlip] using he
      · simp [fullFlip,hj]
    · right
      intro j
      by_cases hj : j = i
      · subst j
        simpa [fullFlip] using he
      · simp [fullFlip,hj]
  rcases hc with hc | hc
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu hc)) (sub_nonpos.mpr (hf hc))
  exact mul_nonneg (sub_nonneg.mpr (hu hc)) (sub_nonneg.mpr (hf hc))

end
end IsingStability.Stopped.Censor

