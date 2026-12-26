import RefreshBox

/-! # Rebinning and legal updates for every cut on a common full set -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockGrid ClockPast
variable {d R n : ℕ} {J h β : ℝ}

def Clean (w : Record d J h β R) : Prop :=
  ∀ i, 0 < Midpoint.mass (clockBins d J h β) (w.2.2 i).val

theorem clean_weight (x : Span) (w : Record d J h β R)
    (hw : 0 < clockRecordWeight _ x.val w) : Clean w := by
  intro i
  refine lt_of_le_of_ne (Midpoint.mass_nonneg _
    (clockBins_bounds d J h β _ (w.2.2 i).property).1) ?_
  intro hi
  apply hw.ne'
  rw [clockRecordWeight,cellProduct,Finset.prod_eq_zero (Finset.mem_univ i) hi.symm,mul_zero]

theorem clean_rebin (w : Record d J h β R) (v : Tape d) (hw : Clean w) :
    bins (clockBins d J h β) (heatThresholds_one _) (markArray w w.1 v) = w.2.2 := by
  rw [marks_exact]
  exact funext fun i => redraw_bin _ (heatThresholds_one _) (clockBins_bounds d J h β) (w.2.2 i) (v (ringKey w.2.1 i)) (hw i)

variable (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

include hd hJ hb in
theorem clean_seed : ∀ᵐ t ∂seedLaw, ∀ R x,
    Clean (S.cube R t x).1 ∧ followsHeat (S.cube R t x) := by
  have hq (R : ℕ) (q : Time) : ∀ᵐ t ∂seedLaw,
      Clean (S.cube R t (asSpan q)).1 ∧ followsHeat (S.cube R t (asSpan q)) := by
    have h := on_support (fun t => (S.cube R t (asSpan q)).1)
      (clockRecordWeight _ (asSpan q).val) Clean (record_atom S hd R (asSpan q) hJ hb)
      (clean_weight (asSpan q))
    exact h.and ((S.heat_law hd hJ hb).legal R (asSpan q))
  filter_upwards [ae_all_iff.mpr fun R => ae_all_iff.mpr (hq R)] with t ht
  intro R x
  obtain ⟨r,hx,he⟩ := S.cube_right R t x
  obtain ⟨q,hq,hu⟩ := between_times x.property hx
  rw [← he (asSpan q) hq.le hu]
  exact ht R q

def Valid (ω : Space d) (R : ℕ) (x : Span) : Prop :=
  let z := S.cube R ω.1 x
  let v := markArray z.1 z.1.1 ω.2
  bins (clockBins d J h β) (heatThresholds_one _) v = z.1.2.2 ∧
    rawHistory (torusProb J h β) (torusDepth (clockCentre d R)) (R+1) z.1.2.1
      (fun i => (v i).val) z.2

include hd hJ hb in
theorem valid_all : ∀ᵐ ω ∂common d, ∀ R x, Valid S ω R x := by
  filter_upwards [common_ae (clean_seed S hd hJ hb)] with ω hω
  intro R x
  obtain ⟨hw,hf⟩ := hω R x
  have he := clean_rebin _ ω.2 hw
  refine ⟨he,?_⟩
  apply (history_iff (clockBins d J h β) (heatThresholds_one _) _ (clockBins_mem J h β) _ _ _ _ _).mpr
  rw [he]
  exact hf

include hJ hb in
theorem sample (R : ℕ) (x : Span) :
    (observe S hd R x).Sample (common d) (torusProb J h β)
      (torusDepth (clockCentre d R)) (R+1) x.val where
  order := observe_order S hd R x hJ hb
  independent n a E hE := by
    rw [observe_box S hd R x hJ hb a E hE,observe_word S hd R x hJ hb a]
  legal := by
    filter_upwards [valid_all S hd hJ hb] with ω hω
    simp only [observe,sites_exact]
    exact (hω R x).2

end UniformMark
end
end IsingStability.Stopped


