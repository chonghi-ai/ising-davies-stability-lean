import Cone25Bound
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Uniform finite determination on every compact time interval -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Paths Ω d J h β}

theorem HeatLaw.eventually_inside (hp : HeatLaw μ P) (hd : 0 < d)
    (R : ℕ) (T : Span) :
    ∀ᵐ t ∂μ, ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U, ¬outside hr (P U t T).1 := by
  let L := R+d*(R+1)
  let A (m : ℕ) := {t | outside (show R ≤ L+(m+1) by unfold L; omega) (P (L+(m+1)) t T).1}
  have hs : Summable (fun m : ℕ => clockTail d R (m+1) T.val) := by
    have h0 : Summable (fun m : ℕ => clockTail d R m T.val) :=
      ((speedTerm_hasSum d T.val).summable.div_const (↑(2*d : ℕ) : ℝ)).mul_left
        (↑((2*R+3)^d : ℕ) : ℝ)
    exact (summable_nat_add_iff 1).mpr h0
  have ht : (∑' m, μ (A m)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum ?_) hs.tsum_ofReal_lt_top)
    intro m
    exact hp.outside_risk hd _ T _ (by omega) (by unfold L; omega)
  filter_upwards [ae_eventually_notMem ht] with t ha
  obtain ⟨m,hm⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_ge_atTop (L+(m+1))] with U hU
  obtain ⟨n,hn,hu⟩ : ∃ n, m ≤ n ∧ U = L+(n+1) := ⟨U-(L+1),by omega,by omega⟩
  subst U
  exact ⟨by unfold L; omega,hm n hn⟩

/-- The geometric test, the actual value, and uniqueness among all
legal terminal configurations with this same local word. -/
def Determines (hr : R ≤ U) (a : Shot d J h β U) (b : Shot d J h β R) : Prop :=
  ¬outside hr a.1 ∧ b = predict hr a.1 ∧
    ∀ z : Shot d J h β U, z.1 = a.1 → followsHeat z →
      clipAtom _ (clockInclude d hr) z = b

omit [MeasurableSpace Ω] in
theorem CoherentPath.determines {t : Ω} (hc : CoherentPath P t) (hr : R ≤ U)
    {x T : Span} (hx : x ≤ T) (hh : ¬outside hr (P U t T).1) :
    Determines hr (P U t x) (P R t x) := by
  have hn : ¬outside hr (P U t x).1 := fun h => hh (hc.outside_mono hr hx h)
  have he : ¬reach hr (P U t x).1 := fun h => hn (outside_of_reach hr _ h)
  have hf := (hc.clip hr x).trans (predict_correct hr (hc.legal U x) he)
  refine ⟨hn,hf,fun z hz hl => ?_⟩
  rw [predict_correct hr hl (by rwa [hz]),hz,hf]

def FiniteCones (P : Paths Ω d J h β) (t : Ω) :=
  CoherentPath P t ∧ ∀ R (T : Span), ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U,
    ∀ x : Span, x ≤ T → Determines hr (P U t x) (P R t x)

theorem HeatLaw.finite_cones (hp : HeatLaw μ P) (hd : 0 < d)
    (hc : ∀ᵐ t ∂μ, CoherentPath P t) : ∀ᵐ t ∂μ, FiniteCones P t := by
  have hh : ∀ᵐ t ∂μ, ∀ R m : ℕ, ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U,
      ¬outside hr (P U t ⟨(m:ℝ),by positivity⟩).1 :=
    ae_all_iff.mpr fun R => ae_all_iff.mpr fun _ => hp.eventually_inside hd R _
  filter_upwards [hc,hh] with t h ht
  refine ⟨h,fun R T => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt T.val
  filter_upwards [ht R m] with U hu
  obtain ⟨hr,hr'⟩ := hu
  exact ⟨hr,fun x hx => h.determines hr (le_trans hx (show T ≤ (⟨(m:ℝ),by positivity⟩ : Span) from hm.le)) hr'⟩

theorem HeatLaw.uniform_prediction_cost (hp : HeatLaw μ P) (hd : 0 < d)
    (hc : ∀ᵐ t ∂μ, CoherentPath P t) (hr : R ≤ U) (T : Span)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    μ {t | ∃ x : Span, x ≤ T ∧ ¬Determines hr (P U t x) (P R t x)} ≤
      ENNReal.ofReal (clockTail d R m T.val) := by
  refine le_trans (measure_mono_ae ?_) (hp.outside_risk hd hr T m hm hbuf)
  filter_upwards [hc] with t ht
  rintro ⟨x,hx,he⟩
  exact Classical.byContradiction fun hn => he (ht.determines hr hx hn)

omit [MeasurableSpace Ω] in
theorem FiniteCones.same_clock {t : Ω} (hc : FiniteCones P t)
    {Ω' : Type} {Q : Paths Ω' d J h β} {u : Ω'} (hq : CoherentPath Q u)
    (he : ∀ U x, (P U t x).1 = (Q U u x).1) :
    ∀ R x, P R t x = Q R u x := by
  intro R x
  obtain ⟨U,hr,h⟩ := (hc.2 R x).exists
  exact ((hq.clip hr x).trans ((h x le_rfl).2.2 _ (he _ _).symm (hq.legal _ _))).symm

end ClockGrid
end
end IsingStability.Stopped

