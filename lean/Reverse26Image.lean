import ArrivalLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Measurable common support via compact subsets of the graph -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


open MeasurableSpace
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {f : X → Y}

theorem graph_support (hf : Measurable f) (E : Set X) (hm : MeasurableSet E) (he : E ∈ ae P) :
    ∃ C : Set Y, MeasurableSet C ∧ C ⊆ f '' E ∧ C ∈ ae (P.map f) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  let g (x : X) := (x,f x)
  have hg : Measurable g := measurable_id.prodMk hf
  let G := {p : X × Y | p.1 ∈ E ∧ f p.1 = p.2}
  have hG : MeasurableSet G :=
    (measurable_fst hm).inter (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  obtain ⟨ε,_,hε,hε'⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 from zero_lt_one)
  choose K hK hcompact hbound using fun i =>
    hG.exists_isCompact_sdiff_lt (measure_ne_top (P.map g) G) (hε i).1.ne'
  let C := ⋃ i, Prod.snd '' K i
  have hc : MeasurableSet C :=
    MeasurableSet.iUnion fun i => ((hcompact i).image continuous_snd).measurableSet
  refine ⟨C,hc,?_,?_⟩
  · intro y hy
    obtain ⟨i,p,hp,rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨p.1,(hK i hp).1,(hK i hp).2⟩
  rw [mem_ae_iff_prob_eq_one hc,← prob_compl_eq_zero_iff hc,Measure.map_apply hf hc.compl]
  refine le_bot_iff.mp (ge_of_tendsto hε' (Eventually.of_forall fun i => ?_))
  have h := hbound i
  rw [Measure.map_apply hg (hG.diff (hcompact i).measurableSet)] at h
  refine (measure_mono_ae ?_).trans h.le
  filter_upwards [he] with x hx
  exact fun hy => ⟨⟨hx,rfl⟩,fun hk => hy (Set.mem_iUnion.mpr ⟨i,g x,hk,rfl⟩)⟩

end Schedule
end ClockGrid
end
end IsingStability.Stopped
