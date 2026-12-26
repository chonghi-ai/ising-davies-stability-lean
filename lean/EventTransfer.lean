import EventSample

/-! # Transfer of raw marked finite-dimensional laws by a common conditional kernel -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}

open ClockPast UniformMark MeasureTheory
open scoped ENNReal
variable {J h β : ℝ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I] {r : I → ℕ}

theorem HeatLaw.raw_formula (hp : HeatLaw μ P) (hd : 0 < d)
    (x : I → Span) (E : RawTest d J h β r) (hE : ∀ z, MeasurableSet (E z)) :
    NullMeasurableSet (rawEvent P x E) (μ.prod (noise d)) ∧
    (μ.prod (noise d)) (rawEvent P x E) =
      ∑' z : Readings d J h β r, μ {ω | readings P r x ω = z} * noise d (fill z ⁻¹' E z) := by
  let _ := hp.probability
  let A (z : Readings d J h β r) :=
    {ω | readings P r x ω = z} ×ˢ (fill z ⁻¹' E z)
  have hA (z) : NullMeasurableSet (A z) (μ.prod (noise d)) :=
    (hp.joint_null hd r x (fun a => a = z)).prod ((fill_measurable z) (hE z)).nullMeasurableSet
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi.1) hj.1)
  have eq : rawEvent P x E = ⋃ z, A z := by
    ext p
    constructor
    · exact fun hp => Set.mem_iUnion.mpr ⟨_,rfl,hp⟩
    intro he
    obtain ⟨z,hz,h⟩ := Set.mem_iUnion.mp he
    change readings P r x p.1 = z at hz
    subst z
    exact h
  rw [eq]
  refine ⟨NullMeasurableSet.iUnion hA,?_⟩
  rw [measure_iUnion₀ disj.aedisjoint hA]
  exact tsum_congr fun z => Measure.prod_prod _ _

/-- The tape is independent of the entire binned history on each side.
This makes no assertion about arbitrary, unspecified within-bin couplings. -/
theorem HeatLaw.raw_transfer (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (hd : 0 < d)
    (hw : SameClocks μ P ν Q) (x : I → Span) (E : RawTest d J h β r)
    (hE : ∀ z, MeasurableSet (E z)) :
    (μ.prod (noise d)) (rawEvent P x E) = (ν.prod (noise d)) (rawEvent Q x E) := by
  rw [(hp.raw_formula hd x E hE).2,(hq.raw_formula hd x E hE).2]
  exact tsum_congr fun z =>
    congrArg (· * noise d (fill z ⁻¹' E z)) (hp.joint_eq hq hd hw r x (fun w => w = z))

theorem Schedule.raw_transfer (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hp : HeatLaw μ P) (hw : PoissonSlices μ P) (x : I → Span)
    (E : RawTest d J h β r) (hE : ∀ z, MeasurableSet (E z)) :
    (μ.prod (noise d)) (rawEvent P x E) = common d (rawEvent S.cube x E) :=
  hp.raw_transfer (S.heat_law hd hJ hb) hd (hw.same (S.slices hd hJ hb)) x E hE

omit [Fintype I] in
theorem HeatLaw.raw_indistinguishable {T : Paths Ω d J h β} (hp : HeatLaw μ P)
    (hq : HeatLaw μ T) (hd : 0 < d) (hr : RightLocal μ P) (hs : RightLocal μ T)
    (hw : ∀ U q, ∀ᵐ t ∂μ, (P U t (asSpan q)).1 = (T U t (asSpan q)).1) :
    ∀ᵐ t ∂μ, ∀ (F : RingKey d → ↥(clockBins d J h β) → Mark) R x,
      (realWord F 0 (P R t x).1,(P R t x).2) = (realWord F 0 (T R t x).1,(T R t x).2) := by
  filter_upwards [hp.indistinguishable hq hd hr hs hw] with t ht
  intro F R x
  rw [ht]

end ClockGrid
end
end IsingStability.Stopped

