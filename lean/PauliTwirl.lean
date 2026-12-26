import PauliActions

/-!
# One-site conditional expectation

Average the two commuting involutions successively. Their product
on observables is conjugation by Y.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [DecidableEq V]

theorem fullFlip_comm (i j : V) (σ : Spin V) :
    fullFlip i (fullFlip j σ) = fullFlip j (fullFlip i σ) := by
  by_cases h : i = j
  · subst i
    rfl
  funext k
  by_cases hk : k = i
  · subst k
    simp [fullFlip, h]
  by_cases hj : k = j
  · subst k
    simp [fullFlip, Ne.symm h]
  simp [fullFlip, hk, hj]

theorem fullFlip_agree (i j : V) (σ τ : Spin V) :
    fullFlip i σ j = fullFlip i τ j ↔ σ j = τ j := by
  by_cases h : j = i
  · subst j
    simp [fullFlip]
  simp [fullFlip, h]

variable [Fintype V]

theorem spinAd_comm (i : V) (z : Bool) (j : V) (w : Bool) (O : Block (Spin V)) :
    spinAd i z (spinAd j w O) = spinAd j w (spinAd i z O) := by
  ext σ τ
  cases z <;> cases w
  · simp only [spinAd_X_apply, fullFlip_comm i j]
  · simp only [spinAd_X_apply, spinAd_Z_apply, fullFlip_agree]
  · simp only [spinAd_X_apply, spinAd_Z_apply, fullFlip_agree]
  · simp only [spinAd_Z_apply]
    split_ifs <;> rfl

theorem fullQ_spinAd_eq (i : V) (z : Bool) (k : V) (O : Block (Spin V)) :
    fullQ k (spinAd i z O) = fullQ k O := by
  rw [fullQ_spinAd, fullQ_spinAd, spinAd_comm k false, spinAd_comm k true,
    ← map_sub, ← map_sub, spinAd_norm, spinAd_norm]

def spinHalf (i : V) (z : Bool) : EndBlock (Spin V) :=
  (1/2 : ℝ) • (LinearMap.id + spinAd i z)

theorem spinHalf_apply (i : V) (z : Bool) (O : Block (Spin V)) :
    spinHalf i z O = (1/2 : ℝ) • (O + spinAd i z O) := rfl

theorem spinHalf_comm (i : V) (z : Bool) (j : V) (w : Bool) (O : Block (Spin V)) :
    spinAd i z (spinHalf j w O) = spinHalf j w (spinAd i z O) := by
  rw [spinHalf_apply, spinHalf_apply, map_smul, map_add, spinAd_comm]

theorem spinHalf_fix (i : V) (z : Bool) (O : Block (Spin V)) :
    spinAd i z (spinHalf i z O) = spinHalf i z O := by
  rw [spinHalf_apply, map_smul, map_add, spinAd_involutive, add_comm]

theorem spinHalf_norm (i : V) (z : Bool) (O : Block (Spin V)) :
    ‖spinHalf i z O‖ ≤ ‖O‖ := by
  rw [spinHalf_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le O _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [spinAd_norm]
  linarith

theorem spinHalf_sub (i : V) (z : Bool) (O : Block (Spin V)) :
    ‖O - spinHalf i z O‖ = (1/2:ℝ) * ‖spinAd i z O - O‖ := by
  rw [norm_sub_rev, spinHalf_apply, show
    (1/2 : ℝ) • (O + spinAd i z O) - O = (1/2 : ℝ) • (spinAd i z O - O) by module]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem spinHalf_osc (i : V) (z : Bool) (j : V) (w : Bool) (O : Block (Spin V)) :
    ‖spinAd i z (spinHalf j w O) - spinHalf j w O‖ ≤ ‖spinAd i z O - O‖ := by
  rw [spinHalf_comm, ← map_sub]
  exact spinHalf_norm _ _ _

def spinTwirl (i : V) (O : Block (Spin V)) := spinHalf i true (spinHalf i false O)

theorem spinTwirl_fix (i : V) (z : Bool) (O : Block (Spin V)) :
    spinAd i z (spinTwirl i O) = spinTwirl i O := by
  cases z
  · rw [spinTwirl, spinHalf_comm, spinHalf_fix]
  · exact spinHalf_fix _ _ _

theorem spinTwirl_comm (i : V) (z : Bool) (j : V) (O : Block (Spin V)) :
    spinAd i z (spinTwirl j O) = spinTwirl j (spinAd i z O) := by
  rw [spinTwirl, spinTwirl, spinHalf_comm, spinHalf_comm]

theorem spinTwirl_q (i j : V) (O : Block (Spin V)) : fullQ i (spinTwirl j O) ≤ fullQ i O := by
  rw [fullQ_spinAd, fullQ_spinAd, spinTwirl]
  exact add_le_add ((spinHalf_osc _ _ _ _ _).trans (spinHalf_osc _ _ _ _ _))
    ((spinHalf_osc _ _ _ _ _).trans (spinHalf_osc _ _ _ _ _))

theorem spinTwirl_sub (i : V) (O : Block (Spin V)) :
    ‖O - spinTwirl i O‖ ≤ (1/2:ℝ) * fullQ i O := by
  refine (norm_sub_le_norm_sub_add_norm_sub O (spinHalf i false O) (spinTwirl i O)).trans ?_
  rw [spinTwirl, spinHalf_sub, spinHalf_sub, fullQ_spinAd, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (spinHalf_osc _ _ _ _ _) (by norm_num))

end
end IsingStability.Stopped
