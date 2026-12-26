import ZeroBathComm
import PauliFixed

/-! # Stationary projection and bulk of the zero site -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

def zeroBathLimit : EndBlock (Spin (TorusSite d L)) :=
  (1/2:ℝ) • (zeroBathPinch J h i + zeroBathFlip J h i)

def zeroBathOdd : EndBlock (Spin (TorusSite d L)) :=
  (1/2:ℝ) • (zeroBathPinch J h i - zeroBathFlip J h i)

variable (M : Block (Spin (TorusSite d L)))

theorem zeroBathLimit_apply : zeroBathLimit J h i M =
    (1/2:ℝ) • (zeroBathPinch J h i M + zeroBathFlip J h i M) := rfl

theorem zeroBathOdd_apply : zeroBathOdd J h i M =
    (1/2:ℝ) • (zeroBathPinch J h i M - zeroBathFlip J h i M) := rfl

theorem zeroBathLimit_flip :
    zeroBathFlip J h i (zeroBathLimit J h i M) = zeroBathLimit J h i M := by
  rw [zeroBathLimit_apply,map_smul,map_add,zeroBathFlip_sq,zeroBathFlip_pinched,add_comm]

theorem zeroBathLimit_iff :
    observableDual (torusSiteGen J h 0 0 i) M = 0 ↔ zeroBathLimit J h i M = M := by
  rw [zeroBath_self_dual,zeroBath_gen,smul_eq_zero_iff_right (by norm_num : (1/2:ℝ) ≠ 0),
    sub_eq_zero]
  constructor
  · intro he
    have hp := (zeroBathFlip_sq J h i M).symm
    rw [he,he] at hp
    rw [zeroBathLimit_apply,hp,he]
    module
  intro he
  exact (congrArg (zeroBathFlip J h i) he).symm.trans ((zeroBathLimit_flip J h i M).trans he)

theorem zeroBathLimit_idem :
    zeroBathLimit J h i (zeroBathLimit J h i M) = zeroBathLimit J h i M := by
  apply (zeroBathLimit_iff J h i _).mp
  rw [zeroBath_self_dual,zeroBath_gen,zeroBathLimit_flip,sub_self,smul_zero]

theorem zeroBath_trivial (z : Bool) :
    spinAd i z (zeroBathLimit J h i M) = zeroBathLimit J h i M := by
  cases z
  · exact spinHalf_fix i false (zeroBathPinch J h i M)
  simp only [zeroBathLimit_apply,zeroBathFlip,LinearMap.comp_apply,map_smul,map_add,
    spinAd_comm i true i false,zeroBathPinch_Z]

theorem zeroBath_bulk (hx : observableDual (torusSiteGen J h 0 0 i) M = 0) (z : Bool) :
    spinAd i z M = M := by
  simpa only [(zeroBathLimit_iff J h i _).mp hx] using zeroBath_trivial J h i M z

theorem zeroBath_bulk_sectors (hx : observableDual (torusSiteGen J h 0 0 i) M = 0)
    (P : TorusSite d L → Prop) [DecidablePred P] (hp : ∀ j, P j → j = i)
    (s t : Spin {k // ¬ P k}) :
    exteriorSector s t (relabelBlock (supportSplit P) M) =
      sectorMean P M s t • (1 : Block (Spin {k // P k})) := by
  have hfix : ∀ j, P j → ∀ z, spinAd j z M = M := by
    intro j hj
    rw [hp j hj]
    exact zeroBath_bulk J h i M hx
  exact spinAd_fixed_sector P M hfix s t

end
end IsingStability.Stopped
