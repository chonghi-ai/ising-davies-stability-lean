import RefreshValid
import ClockMarkRelaxation
import RangeConverse

/-! # A concrete external-observer instance and the two stability criteria -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockGrid ClockPast
variable {d R n : ℕ} {J h β : ℝ}
variable (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

/-- The central output for real t, kept at its initial value for negative times. -/
def centre (t : ℝ) (ω : Space d) (b : Bool) :=
  (S.cube 0 ω.1 ⟨max t 0,le_max_right _ _⟩).2 b (clockCentre d 0)

theorem centre_read (R : ℕ) (x : Span) (ω : Space d) (b : Bool) :
    (observe S hd R x).ends ω b (clockCentre d R) = centre S x.val ω b := by
  have ht : (⟨max x.val 0,le_max_right _ _⟩ : Span) = x :=
    Subtype.ext (max_eq_left x.property)
  rw [centre,ht,S.cube_restrict (Nat.zero_le R) ω.1 x]
  simp only [clipAtom,Function.comp_apply,clockInclude_centre]
  rfl

include hd hJ hb

theorem internal_external : External (common d) d J h β (centre S) := by
  intro t ht R _
  let x : Span := ⟨t,ht⟩
  exact ⟨observe S hd R x,sample S hd hJ hb R x,
    Eventually.of_forall fun ω b => centre_read S hd R x ω b⟩

theorem centre_probability (t : ℝ) (ht : 0 ≤ t) :
    common d {ω | centre S t ω true ≠ centre S t ω false} = ENNReal.ofReal (uInfinity d J h β t) :=
  external_probability _ _ _ _ _ _ (internal_external S hd hJ hb) hd hJ hb t ht

theorem lemma61_common (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (L : ℕ) (hL : 2*R+3 ≤ L) :
    |uTorus d L (by omega) J h β t - disagreement (common d) (centre S) t| ≤ speedTheta d R t ∧
    Tendsto (sideGap d J h β t) atTop (𝓝 (disagreement (common d) (centre S) t)) :=
  external_window _ hd J h β hJ hb _ (internal_external S hd hJ hb) t ht R hR L hL

theorem cor62_common (κ : ℝ) (hk : 0 ≤ κ) :
    (GapRelaxation (disagreement (common d) (centre S)) ↔ StableForAllBudgets d J h β κ) ∧
    (GapRelaxation (disagreement (common d) (centre S)) ↔ FixedRangeMixing d J h β κ) := by
  have he := external_iff_stable _ hd J h β hJ hb _ (internal_external S hd hJ hb) κ hk
  exact ⟨he,he.trans (fixed_range_iff_weighted J h β κ hd hJ hb hk).symm⟩

theorem common_exists :
    ∃ S : Schedule d J h β,
      External (common d) d J h β (centre S) ∧ (∀ᵐ ω ∂common d, ∀ R x, Valid S ω R x) ∧
      (∀ t : ℝ, 0 ≤ t → disagreement (common d) (centre S) t = uInfinity d J h β t) ∧
      ∀ κ : ℝ, 0 ≤ κ →
        (GapRelaxation (disagreement (common d) (centre S)) ↔ StableForAllBudgets d J h β κ) := by
  obtain ⟨T⟩ := schedules hd J h β
  have he := internal_external T hd hJ hb
  exact ⟨T,he,valid_all T hd hJ hb,external_identification _ _ _ _ _ _ he hd hJ hb,
    fun κ hk => (cor62_common T hd hJ hb κ hk).1⟩

end UniformMark
end
end IsingStability.Stopped

