import SiteLocality
import SiteNorm

/-! # Spin and field labels of the balanced zero-temperature-parameter site -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

def zeroBathLabel (σ : Spin (TorusSite d L)) :=
  (σ i, graphField torusNbr J h i σ)

theorem zeroBathLabel_iff (σ τ : Spin (TorusSite d L)) :
    zeroBathLabel J h i σ = zeroBathLabel J h i τ ↔
      σ i = τ i ∧ torusLoss J h i σ = torusLoss J h i τ := by
  simp only [zeroBathLabel,Prod.mk.injEq,torusLoss]
  apply and_congr_right
  intro hs
  rw [hs]
  cases τ i <;> simp [isingLoss]

theorem zeroBath_field_diff (σ τ : Spin (TorusSite d L)) (hk : σ k = τ k) :
    graphField torusNbr J h i (fullFlip k σ) - graphField torusNbr J h i (fullFlip k τ) =
      graphField torusNbr J h i σ - graphField torusNbr J h i τ := by
  simp only [graphField,add_sub_add_right_eq_sub,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : x = k
  · subst x
    simp [fullFlip,hk]
  simp [fullFlip,he]

theorem zeroBath_flip_label (σ τ : Spin (TorusSite d L)) (hk : σ k = τ k) :
    zeroBathLabel J h i (fullFlip k σ) = zeroBathLabel J h i (fullFlip k τ) ↔
      zeroBathLabel J h i σ = zeroBathLabel J h i τ := by
  simp only [zeroBathLabel,Prod.mk.injEq,fullFlip_agree]
  apply and_congr_right
  intro _
  rw [← sub_eq_zero,zeroBath_field_diff J h i k σ τ hk,sub_eq_zero]

theorem zeroBath_own_label (σ τ : Spin (TorusSite d L)) :
    zeroBathLabel J h i (fullFlip i σ) = zeroBathLabel J h i (fullFlip i τ) ↔
      zeroBathLabel J h i σ = zeroBathLabel J h i τ := by
  by_cases he : σ i = τ i
  · exact zeroBath_flip_label J h i i σ τ he
  simp only [zeroBathLabel,Prod.mk.injEq,fullFlip_agree,he,false_and]

end
end IsingStability.Stopped
