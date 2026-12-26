import Cone25Update

/-! # Holding between rings and stabilization of the spin trajectories from raw marks -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
open UniformMark

theorem holds_of_zero {A : Type} [DecidableEq A] (s : Finset ℝ) (p : A → Spin A → ℝ)
    (D : A → ℕ) (k : ℕ) (W U : Bool → Spin A) (r : ClockRecord A s) (i : A)
    (hi : D i < k) (hw : clockContinue s p D k W r U) (h0 : clockProfile r.2.1 i = 0) :
    ∀ c, U c i = W c i := by
  revert U hw h0
  refine clockRecord_induction s (fun q => ∀ U, clockContinue s p D k W q U →
    clockProfile q.2.1 i = 0 → ∀ c, U c i = W c i) ?_ ?_ r
  · rintro U ⟨Y,hY,hU⟩ _ c
    rw [show U = Y from hU]
    exact hY i hi c
  intro q ih j m U hU hh c
  rw [clockProfile_append] at hh
  have hj : i ≠ j := by rintro rfl; simp at hh
  rw [ite_eq_right (Ne.symm hj),Nat.add_zero] at hh
  obtain ⟨Y,hY,he⟩ := (clockContinue_append _ _ _ _ _ _ _ _ _).mp hU
  rw [he i hi c,heatRing,Function.update_of_ne hj]
  exact ih Y hY hh c

namespace Schedule
variable (S : Schedule d J h β) {t : Seed} {a b : Span}

theorem latticeSpin_hold (hab : a ≤ b) (i : ClockCube d R)
    (hi : torusDepth (clockCentre d R) i < R+1)
    (h0 : S.offset R t a i = S.offset R t b i) (c : Bool) :
    S.latticeSpin t b c (latticeSite i) = S.latticeSpin t a c (latticeSite i) := by
  rw [← S.offset_add R t hab,Pi.add_apply] at h0
  rw [S.latticeSpin_site,S.latticeSpin_site]
  exact holds_of_zero _ _ _ _ _ _ _ _ hi (S.rings_continue R hab t) (by omega) c

theorem latticeSpin_initial (ht : CoherentPath S.cube t) (c : Bool) (z : Fin d → ℤ) :
    S.latticeSpin t origin c z = c := by
  have h0 := ht.legal (innerRadius z) origin
  unfold followsHeat at h0
  generalize he : S.cube (innerRadius z) t origin = q at h0
  have hw := ht.start (innerRadius z)
  rw [he] at hw
  rcases q with ⟨w,X⟩
  change w = _ at hw
  subst w
  rw [latticeSpin,he]
  exact h0 _ (Nat.lt_succ_of_lt (innerSite_depth z)) c

def localRun (ω : Space d) (x : Span) (U : ℕ) (b : Bool) :=
  let w := (S.cube U ω.1 x).1
  run (torusProb J h β) w.2.1 (markArray w w.1 ω.2) (fun _ => b)

theorem localRun_eq (ω : Space d) (x : Span) (hv : Valid S ω U x) (c : Bool) :
    S.localRun ω x U c =
      periodicEnds _ (torusProb J h β) (clockEncode _ (S.cube U ω.1 x).1.2) c := by
  unfold localRun
  dsimp only
  rw [run_eq (clockBins d J h β) (heatThresholds_one _) _ (clockBins_mem J h β),hv.1]
  rfl

theorem latticeSpin_predict (ω : Space d) (x : Span) (hr : R ≤ U)
    (hv : Valid S ω U x) (hp : Determines hr (S.cube U ω.1 x) (S.cube R ω.1 x))
    (c : Bool) (i : ClockCube d R) :
    S.latticeSpin ω.1 x c (latticeSite i) = S.localRun ω x U c (clockInclude d hr i) := by
  rw [S.latticeSpin_site,S.localRun_eq ω x hv c,hp.2.1]
  rfl

variable (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

include hd hJ hb in
theorem cone_support : ∀ᵐ ω ∂common d, FiniteCones S.cube ω.1 ∧
    (∀ R x, Valid S ω R x) ∧ (∀ R x, Clean (S.cube R ω.1 x).1) := by
  have hp := S.heat_law hd hJ hb
  have hc := hp.all_cuts (S := S) (fun _ _ _ _ => rfl) S.right_local
  filter_upwards [common_ae (hp.finite_cones hd hc),valid_all S hd hJ hb,
    common_ae (clean_seed S hd hJ hb)] with ω h h' h''
  exact ⟨h,h',fun R x => (h'' R x).1⟩

include hd hJ hb in
theorem localRun_stabilizes :
    ∀ᵐ ω ∂common d, ∀ R (T : Span), ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U,
      ∀ x : Span, x ≤ T → ∀ c i,
      S.latticeSpin ω.1 x c (latticeSite i) = S.localRun ω x U c (clockInclude d hr i) := by
  filter_upwards [S.cone_support hd hJ hb] with ω h
  intro R T
  filter_upwards [h.1.2 R T] with U hu
  obtain ⟨hr,hh⟩ := hu
  exact ⟨hr,fun x hx => S.latticeSpin_predict ω x hr (h.2.1 U x) (hh x hx)⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

