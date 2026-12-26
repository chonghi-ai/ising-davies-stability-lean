import RefreshTest
import RefreshExternal
import AuditClockComplete

/-! # Clock tests for a prescribed process with its own continuous marks -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I]

variable {Y : Type} [MeasurableSpace Y] (r : I → ℕ) (x : I → Span)

theorem HeatLaw.marked_sum (hp : HeatLaw μ P) (hd : 0 < d)
    (M : Ω → Y) (hm : Measurable M) (E : Readings d J h β r → Set Y)
    (he : ∀ z, MeasurableSet (E z)) :
    NullMeasurableSet {ω | M ω ∈ E (readings P r x ω)} μ ∧
    μ {ω | M ω ∈ E (readings P r x ω)} =
      ∑' z, μ (M ⁻¹' E z ∩ {ω | readings P r x ω = z}) := by
  let D (z) := M ⁻¹' E z ∩ {ω | readings P r x ω = z}
  have hm' (z) : NullMeasurableSet (D z) μ :=
    (hm (he z)).nullMeasurableSet.inter (hp.joint_null hd r x (· = z))
  have hdis : Pairwise (Function.onFun Disjoint D) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hu hv => h (Eq.trans (Eq.symm hu.2) hv.2)
  have hd' : {ω | M ω ∈ E (readings P r x ω)} = ⋃ z, D z := by
    ext ω
    simp [D]
  rw [hd']
  exact ⟨NullMeasurableSet.iUnion hm',measure_iUnion₀ hdis.aedisjoint hm'⟩

theorem HeatLaw.marked_transfer (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (hd : 0 < d)
    (M : Ω → Y) (N : Ω' → Y) (hm : Measurable M) (hn : Measurable N)
    (ht : ∀ C : Set Y, MeasurableSet C → JointClockTest μ P (M ⁻¹' C) ν Q (N ⁻¹' C) x)
    (E : Readings d J h β r → Set Y) (he : ∀ z, MeasurableSet (E z)) :
    μ {ω | M ω ∈ E (readings P r x ω)} = ν {ω | N ω ∈ E (readings Q r x ω)} := by
  rw [(hp.marked_sum r x hd M hm E he).2,(hq.marked_sum r x hd N hn E he).2]
  exact tsum_congr fun z => (ht (E z) (he z)).spins hd hp hq r (· = z)

end ClockGrid
end
end IsingStability.Stopped

