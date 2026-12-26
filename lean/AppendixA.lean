import CoverApply
import CoverRootBound

/-! # Exact local threshold and the three sufficient conditions of Appendix A -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L) (hl : 3 ≤ L) (hj : 0 < J)

include hl hj in
theorem zeroBath_half_iff (t : ℝ) (ht : 0 ≤ t) :
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) ≤ 1/2 ↔
    coverOptTime d ≤ t := by
  rw [zeroBath_diamond_torus J h i hl hj t ht]
  exact coverOptTime_iff d t

include hl hj in
theorem zeroBath_least_time :
    IsLeast {t : ℝ | 0 ≤ t ∧
      diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) ≤ 1/2}
      (coverOptTime d) :=
  ⟨⟨(coverOptTime_pos d).le,(zeroBath_half_iff J h i hl hj _ (coverOptTime_pos d).le).mpr le_rfl⟩,
    fun t hx => (zeroBath_half_iff J h i hl hj t hx.1).mp hx.2⟩

section
variable (ext : MRSCTInput) (d' k : ℕ) (β ε ν : ℝ) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
include ext hj hb he hn
theorem appendix_opt (hc : coverOptCriterion d' k J h β ε ν) :
    CoverMixing d' k J h β ε ν :=
  cover_apply ext d' k J h β ε ν hj hb he hn (coverOptTime d') (coverOptTime_pos d')
    ((coverOptTime_iff d' _).mpr le_rfl) hc

theorem appendix_fast (hc : coverFastCriterion d' k J h β ε ν) :
    CoverMixing d' k J h β ε ν :=
  appendix_opt J h hj ext d' k β ε ν hb he hn (coverOptCriterion_of_fast _ _ _ _ _ _ _ hc)

theorem appendix_A2 (hc : coverCriterion d' k J h β ε ν) :
    CoverMixing d' k J h β ε ν :=
  appendix_fast J h hj ext d' k β ε ν hb he hn (coverCriterion_improves _ _ _ _ _ _ _ hc)
end

end
end IsingStability.Stopped
