import MSWForward
import Mathlib.Analysis.Matrix.Spectrum

/-! # Real symmetric representation and positivity of the trace -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def reversibleMatrix (d L : ℕ) (J β : ℝ) :
    Matrix (Spin (TorusSite d L)) (Spin (TorusSite d L)) ℝ :=
  fun x y => ∑ i, ((if x = y then isingRate β (torusLoss J 0 i x) else 0) -
    if fullFlip i x = y then
      Real.sqrt (gibbsProb J 0 β y) * isingRate β (torusLoss J 0 i y) /
      Real.sqrt (gibbsProb J 0 β x) else 0)

include hl

theorem reversible_symmetric : (reversibleMatrix d L J β).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply,star_trivial,reversibleMatrix]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · by_cases h : x = y
    · subst y; rfl
    · simp [h,Ne.symm h]
  · by_cases h : fullFlip i x = y
    · subst y
      rw [ite_eq_left (fullFlip_involutive i x),ite_eq_left rfl,
        div_eq_div_iff (Real.sqrt_pos.mpr (gibbsProb_pos _ _ _ _)).ne'
          (Real.sqrt_pos.mpr (gibbsProb_pos _ _ _ _)).ne',
        mul_right_comm,← pow_two,Real.sq_sqrt (gibbsProb_pos _ _ _ _).le,
        mul_right_comm,← pow_two,Real.sq_sqrt (gibbsProb_pos _ _ _ _).le]
      exact gibbs_balance hl _ _ _ _ _
    · have hn : fullFlip i y ≠ x := fun he => h (by rw [← he,fullFlip_involutive i y])
      rw [ite_eq_right h,ite_eq_right hn]

theorem reversible_trace_pos : 0 < (reversibleMatrix d L J β).trace := by
  let : Nonempty (TorusSite d L) := ⟨fun _ => ⟨0,by omega⟩⟩
  unfold Matrix.trace
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro x _
  simp only [Matrix.diag_apply,reversibleMatrix,ite_true]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have hn : fullFlip i x ≠ x := by
    intro he
    have ha := congrFun he i
    cases hi : x i <;> simp [fullFlip,hi] at ha
  rw [ite_eq_right hn,sub_zero]
  exact isingRate_pos _ _

end
end IsingStability.Stopped

