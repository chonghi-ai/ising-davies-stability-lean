import ZeroBathEntry

/-! # Local commutation for arbitrary couplings and fields -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

theorem zeroBathFlip_comp (M : Block (Spin (TorusSite d L))) (σ τ : Spin (TorusSite d L)) :
    zeroBathFlip J h i (zeroBathFlip J h k M) σ τ =
      if zeroBathLabel J h i σ = zeroBathLabel J h i τ ∧
        zeroBathLabel J h k σ = zeroBathLabel J h k τ
      then M (fullFlip k (fullFlip i σ)) (fullFlip k (fullFlip i τ))
      else 0 := by
  simp only [zeroBathFlip_apply]
  by_cases he : zeroBathLabel J h i σ = zeroBathLabel J h i τ
  · have hs := ((zeroBathLabel_iff J h i _ _).mp he).1
    simp only [he,true_and,↓reduceIte,zeroBath_flip_label J h k i σ τ hs]
  simp [he]

theorem zeroBathFlip_comm (M : Block (Spin (TorusSite d L))) :
    zeroBathFlip J h i (zeroBathFlip J h k M) = zeroBathFlip J h k (zeroBathFlip J h i M) := by
  ext σ τ
  simp only [zeroBathFlip_comp,fullFlip_comm i k,and_comm]

theorem zeroBath_comm : Commute (torusSiteGen J h 0 0 i) (torusSiteGen J h 0 0 k) := by
  apply LinearMap.ext
  intro M
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  simp only [zeroBath_gen,map_smul,map_sub,zeroBathFlip_comm J h i k]
  module

theorem zeroBath_observable_comm :
    Commute (observableDual (torusSiteGen J h 0 0 i)) (observableDual (torusSiteGen J h 0 0 k)) := by
  rw [zeroBath_self_dual,zeroBath_self_dual]
  exact zeroBath_comm J h i k

end
end IsingStability.Stopped
