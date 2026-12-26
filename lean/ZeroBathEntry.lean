import ZeroBathPinch
import FlowDualExp

/-! # The balanced zero site is self-dual and its loss is scalar -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

theorem zeroBath_rate (u : ℝ) : isingRate 0 u = 1/2 := by
  norm_num [isingRate]

theorem zeroBath_gen (M : Block (Spin (TorusSite d L))) :
    torusSiteGen J h 0 0 i M = (1/2:ℝ) • (zeroBathFlip J h i M - M) := by
  ext σ τ
  simp only [torusSiteGen,siteOp_apply,zeroBath_rate,add_self_div_two,mul_zero,ite_self,
    zero_smul,sub_zero,Matrix.smul_apply,Matrix.sub_apply,smul_sub,zeroBathFlip_apply,
    ← zeroBathLabel_iff,zeroBath_own_label]
  split <;> simp

theorem zeroBath_self_dual :
    observableDual (torusSiteGen J h 0 0 i) = torusSiteGen J h 0 0 i := by
  apply LinearMap.ext
  intro M
  ext σ τ
  simp only [torusSiteGen_entry,zeroBath_gen,zeroBath_rate,add_self_div_two,mul_zero,ite_self,
    zero_smul,sub_zero,Matrix.smul_apply,Matrix.sub_apply,smul_sub,zeroBathFlip_apply,
    ← zeroBathLabel_iff]
  split <;> simp

theorem zeroBath_flow_dual (t : ℝ) (M : Block (Spin (TorusSite d L))) :
    flowDual (torusSiteGen J h 0 0 i) t M = EntryFlow.flow (torusSiteGen J h 0 0 i) t M := by
  rw [flowDual_eq_exp _ (torusSiteGen_gkls J h 0 0 le_rfl i),zeroBath_self_dual]

theorem zeroBath_unit (σ τ : Spin (TorusSite d L)) :
    torusSiteGen J h 0 0 i (Matrix.single σ τ 1) =
      (1/2:ℝ) • ((if zeroBathLabel J h i σ = zeroBathLabel J h i τ
        then Matrix.single (fullFlip i σ) (fullFlip i τ) 1 else 0) - Matrix.single σ τ 1) := by
  rw [zeroBath_gen]
  congr 2
  ext x y
  have hs (s t : Spin (TorusSite d L)) : fullFlip i s = t ↔ s = fullFlip i t :=
    (fullFlip_involutive i).eq_iff
  rw [zeroBathFlip_apply]
  by_cases hx : σ = fullFlip i x
  · subst σ
    by_cases hy : τ = fullFlip i y
    · subst τ
      simp only [zeroBath_own_label,fullFlip_involutive i x,fullFlip_involutive i y]
      split <;> simp
    have h' := not_iff_not.mpr (hs τ y) |>.mpr hy
    split_ifs <;> simp [hy,h']
  have h' := not_iff_not.mpr (hs σ x) |>.mpr hx
  split_ifs <;> simp [hx,h']

end
end IsingStability.Stopped
