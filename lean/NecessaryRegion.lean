import OddObstruction
import PhaseRelaxation
import RangeConverse
import SparseLiminf

/-!
# Necessary direction of Theorem 1.1

Only MSW occurs as an external input. No positivity theorem, infinite
process or graphical identification enters this direction.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d : ℕ} (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hs : 2 ≤ d → MSWInput d (βc*J))
include hd hJ hβ hk hs

theorem rapid_requires_region (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    IsingRegion d h β βc := by
  unfold IsingRegion
  by_contra! hn
  obtain ⟨hne,hle,hh⟩ := hn
  subst h
  exact (msw_no_poly (hs (by omega)) J β κ hJ hβ hk
    (mul_le_mul_of_nonneg_right hle hJ)).1 hp

theorem stability_requires_region (hp : StableForAllBudgets d J h β κ) :
    IsingRegion d h β βc :=
  rapid_requires_region hd J h β βc κ hJ hβ hk hs
    ((polylog_mixing_iff_stable hd J h β κ hJ hβ hk).mpr hp)

theorem fixed_range_requires_region (hp : FixedRangeMixing d J h β κ) :
    IsingRegion d h β βc :=
  rapid_requires_region hd J h β βc κ hJ hβ hk hs
    ((finite_volume_equivalences J h β κ hd hJ hβ hk).2.mpr hp)

/-- A weaker lower bound on *all* large sizes, including even tori. -/
theorem slow_all_sides (hn : ¬ IsingRegion d h β βc) :
    ∃ b₀ : ℕ, 3 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      gapConstant d * b / Real.log b < classicalQuarterTime d J h β b ∧
      classicalQuarterTime d J h β b ≤ gibbsHalfTime d J h β κ b := by
  rcases dimension_only_alternative hd J h β κ hJ hβ hk with he|he
  · exact (hn (stability_requires_region hd J h β βc κ hJ hβ hk hs he.1)).elim
  · exact he.2

omit hk in
theorem relaxation_requires_region (hp : GapRelaxation (uInfinity d J h β)) :
    IsingRegion d h β βc :=
  rapid_requires_region hd J h β βc 0 hJ hβ le_rfl hs
    ((finite_volume_equivalences J h β 0 hd hJ hβ le_rfl).1.mp hp)

omit hk in
theorem slow_integer_times (hn : ¬ IsingRegion d h β βc) :
    sparseTimeCutoff d 1 < sparseTimeCutoff d (1/2) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → sparseTimeCutoff d (1/2) < (n : ℝ)^d * uInfinity d J h β n :=
  sparse_liminf_obstruction hd J h β hJ hβ
    (mt (relaxation_requires_region hd J h β βc hJ hβ hs) hn)

end
end IsingStability.Stopped

