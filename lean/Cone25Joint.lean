import Cone25Ring

/-! # Common good set for the heat equation at all lattice rings and finite raw simulation -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
open UniformMark

namespace Schedule
variable (S : Schedule d J h β)

theorem hold_by_count {t : Seed} {a b : Span} (hab : a ≤ b) (z : Fin d → ℤ)
    (hz : S.localN t z a = S.localN t z b) (c : Bool) :
    S.latticeSpin t b c z = S.latticeSpin t a c z := by
  have he := S.latticeSpin_hold (t := t) hab (innerSite z)
    (Nat.lt_succ_of_lt (innerSite_depth z)) hz c
  rwa [innerSite_lattice] at he

theorem lattice_ae (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∀ᵐ ω ∂common d, FiniteCones S.cube ω.1 ∧ (∀ R x, Valid S ω R x) ∧
      (∀ c z, S.latticeSpin ω.1 origin c z = c) ∧
      (∀ k : RingKey d, ∃ u : Span, u < S.arrival k ω.1 ∧
        ∀ y : Span, u ≤ y → y < S.arrival k ω.1 →
        ∀ c, S.latticeSpin ω.1 (S.arrival k ω.1) c k.1 =
          decide ((S.markAt k ω).val ≤ latticeProb J h β k.1 (S.latticeSpin ω.1 y c))) ∧
      (∀ R (T : Span), ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U, ∀ x : Span, x ≤ T → ∀ c i,
        S.latticeSpin ω.1 x c (latticeSite i) = S.localRun ω x U c (clockInclude d hr i)) := by
  filter_upwards [S.cone_support hd hJ hb,common_ae (S.ordinary_ae hd hJ hb),
    common_ae (S.recurrent_ae hd),S.localRun_stabilizes hd hJ hb] with ω hh ho ht hl
  exact ⟨hh.1,hh.2.1,S.latticeSpin_initial hh.1.1,S.arrival_step ht ho hh.2.2,hl⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

