import AuditClockComplete

/-! # Clock-only transfer and a countable set of compatible prefix observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Paths Ω d J h β}

/-- Single-time marginals are automatic once the temporal slice law is known. -/
theorem PoissonSlices.heat (hw : PoissonSlices μ P)
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hl : ∀ U x, ∀ᵐ t ∂μ, followsHeat (P U t x))
    (hc : ∀ {R U} (hr : R ≤ U) (x : Span), ∀ᵐ t ∂μ,
      P R t x = clipAtom _ (clockInclude d hr) (P U t x)) : HeatLaw μ P where
  legal := hl
  clip := hc
  words R x F := by
    obtain ⟨S⟩ := schedules hd J h β
    exact (hw.same (S.slices hd hJ hb) R Unit (fun _ => x) (fun w => F (w ()))).trans
      ((S.heat_law hd hJ hb).words R x F)

def ReadsLike (μ : Measure Ω) (P : Paths Ω d J h β) (S : Schedule d J h β) : Prop :=
  ∀ (R : ℕ) (x y : Span) (F : Shot d J h β R → Shot d J h β R → Prop),
    μ {t | F (P R t x) (P R t y)} = seedLaw {t | F (S.cube R t x) (S.cube R t y)}

theorem HeatLaw.pair_law (hp : HeatLaw μ P) (hw : PoissonSlices μ P)
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (S : Schedule d J h β) :
    ReadsLike μ P S := by
  intro R x y F
  exact S.transfer hd hJ hb hp hw (fun _ : Bool => R) (fun b => if b then x else y)
    (fun w => F (w true) (w false))

variable {S : Schedule d J h β}

theorem ReadsLike.step (h : ReadsLike μ P S) (R : ℕ) (x y : Span) (hxy : x ≤ y) :
    ∀ᵐ t ∂μ, Follows (P R t x) (P R t y) := by
  rw [ae_iff,h R x y (fun a b => ¬Follows a b)]
  have he : {t | ¬ Follows (S.cube R t x) (S.cube R t y)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t h' => h' (S.cube_follows _ t hxy)
  rw [he,measure_empty]

theorem ReadsLike.rational_steps (h : ReadsLike μ P S) :
    ∀ᵐ t ∂μ, ∀ R a b, a ≤ b → Follows (P R t (asSpan a)) (P R t (asSpan b)) := by
  refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun hab => h.step R _ _ ?_
  exact le_of_not_gt fun hn => (not_lt_of_ge hab) (stamp_mono.mp hn)

theorem HeatLaw.rational_clip (hp : HeatLaw μ P) :
    ∀ᵐ t ∂μ, ∀ R U (hr : R ≤ U) q, P R t (asSpan q) =
      clipAtom _ (clockInclude d hr) (P U t (asSpan q)) :=
  ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hr =>
    ae_all_iff.mpr fun _ => hp.clip hr _

open Schedule

def FlatCount {A : Type} (n : Time → ℕ) (f : Time → A) :=
  Monotone n ∧ ∀ q r, n q = n r → f q = f r

def flatGrid (P : Paths Ω d J h β) (t : Ω) (R : ℕ) :=
  FlatCount (fun q => (P (wide d R) t (asSpan q)).1.1)
    (fun q => P R t (asSpan q))

theorem stable_clip {R : ℕ} {a b : Shot d J h β (wide d R)} (h : Follows a b)
    (he : a.1.1 = b.1.1) :
    clipAtom _ (clockInclude d (le_wide d R)) a =
      clipAtom _ (clockInclude d (le_wide d R)) b := by
  obtain ⟨hw,hc⟩ := h.ordered.2 he
  apply Sigma.ext
  · exact congrArg (clockClip _ (clockInclude d (le_wide d R))) hw
  apply heq_of_eq
  funext v i
  exact hc _ (wide_active d R i) v

theorem HeatLaw.flat (hp : HeatLaw μ P) (hs : ReadsLike μ P S) :
    ∀ᵐ t ∂μ, ∀ R, flatGrid P t R := by
  filter_upwards [hp.rational_clip,hs.rational_steps] with t hc ht
  intro R
  constructor
  · exact fun q r h => (ht (wide d R) q r h).ordered.1
  intro q r he
  dsimp only at he ⊢
  rw [hc R _ (le_wide d R) q,hc R _ (le_wide d R) r]
  rcases le_total q r with h|h
  · exact stable_clip (ht _ _ _ h) he
  exact (stable_clip (ht _ _ _ h) he.symm).symm

end ClockGrid
end
end IsingStability.Stopped
