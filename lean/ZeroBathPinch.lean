import ZeroBathLabel

/-! # The site pinching and the simultaneous flip -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

def zeroBathPinch : EndBlock (Spin (TorusSite d L)) where
  toFun M := Matrix.of fun σ τ =>
    if zeroBathLabel J h i σ = zeroBathLabel J h i τ then M σ τ else 0
  map_add' _ _ := by
    ext σ τ
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' _ _ := by
    ext σ τ
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

def zeroBathFlip : EndBlock (Spin (TorusSite d L)) :=
  (spinAd i false).comp (zeroBathPinch J h i)

variable (M : Block (Spin (TorusSite d L)))

theorem zeroBathPinch_apply (σ τ : Spin (TorusSite d L)) :
    zeroBathPinch J h i M σ τ =
      if zeroBathLabel J h i σ = zeroBathLabel J h i τ then M σ τ else 0 := rfl

theorem zeroBathPinch_idem :
    zeroBathPinch J h i (zeroBathPinch J h i M) = zeroBathPinch J h i M := by
  ext σ τ
  simp only [zeroBathPinch_apply]
  split <;> rfl

theorem zeroBathPinch_X : zeroBathPinch J h i (spinAd i false M) =
    spinAd i false (zeroBathPinch J h i M) := by
  ext σ τ
  simp only [spinAd_X_apply,zeroBathPinch_apply,zeroBath_own_label]

theorem zeroBathFlip_apply (σ τ : Spin (TorusSite d L)) :
    zeroBathFlip J h i M σ τ = if zeroBathLabel J h i σ = zeroBathLabel J h i τ then
      M (fullFlip i σ) (fullFlip i τ) else 0 := by
  simp only [zeroBathFlip,LinearMap.comp_apply,spinAd_X_apply,zeroBathPinch_apply,
    zeroBath_own_label]

theorem zeroBathPinch_Z : spinAd i true (zeroBathPinch J h i M) = zeroBathPinch J h i M := by
  ext σ τ
  by_cases hst : σ i = τ i
  · rw [spinAd_Z_apply,ite_eq_left hst]
  simp only [spinAd_Z_apply,zeroBathPinch_apply,zeroBathLabel_iff,hst,
    false_and,↓reduceIte,neg_zero]

theorem zeroBathFlip_pinched :
    zeroBathFlip J h i (zeroBathPinch J h i M) = zeroBathFlip J h i M := by
  rw [zeroBathFlip,LinearMap.comp_apply,zeroBathPinch_idem]
  rfl

theorem zeroBathFlip_sq :
    zeroBathFlip J h i (zeroBathFlip J h i M) = zeroBathPinch J h i M := by
  simp only [zeroBathFlip,LinearMap.comp_apply,zeroBathPinch_X,zeroBathPinch_idem,
    spinAd_involutive]

end
end IsingStability.Stopped
