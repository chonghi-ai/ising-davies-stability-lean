import Cone25Spin

/-! # Uniform time error for raw reconstruction and the infinite-lattice reading of Lemma 6.1 -/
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
variable (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

include hd hJ hb in
theorem localRun_cost (hr : R ≤ U) (T : Span) (m : ℕ)
    (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    common d {ω | ∃ x : Span, x ≤ T ∧ ∃ c i,
      S.latticeSpin ω.1 x c (latticeSite i) ≠ S.localRun ω x U c (clockInclude d hr i)} ≤
        ENNReal.ofReal (clockTail d R m T.val) := by
  have hp := S.heat_law hd hJ hb
  have hc := hp.all_cuts (S := S) (fun _ _ _ _ => rfl) S.right_local
  have hh := hp.uniform_prediction_cost hd hc hr T m hm hbuf
  rw [← common_first (d := d)] at hh
  refine le_trans (measure_mono_ae ?_) hh
  filter_upwards [valid_all S hd hJ hb] with ω hv
  rintro ⟨x,hx,c,i,he⟩
  exact ⟨x,hx,fun hz => he (S.latticeSpin_predict ω x hr (hv U x) hz c i)⟩

def latticeGap (x : Span) :=
  (common d {ω | S.latticeSpin ω.1 x true 0 ≠ S.latticeSpin ω.1 x false 0}).toReal

theorem latticeGap_centre (x : Span) :
    S.latticeGap x = UniformMark.disagreement (common d) (centre S) x.val := by
  unfold latticeGap UniformMark.disagreement
  simp only [S.latticeSpin_centre]

include hd hJ hb in
theorem lemma61_lattice (x : Span) (R : ℕ) (hr : 1 ≤ R) (L : ℕ) (hl : 2*R+3 ≤ L) :
    S.latticeGap x = uInfinity d J h β x.val ∧
    |uTorus d L (by omega) J h β x.val - S.latticeGap x| ≤ speedTheta d R x.val ∧
    Tendsto (sideGap d J h β x.val) atTop (𝓝 (S.latticeGap x)) := by
  rw [S.latticeGap_centre]
  exact ⟨external_identification _ _ _ _ _ _ (internal_external S hd hJ hb) hd hJ hb _ x.property,
    lemma61_common S hd hJ hb _ x.property R hr L hl⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

