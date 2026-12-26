import Reverse26Factor
import Reverse26Law
import Exhaust26Law

/-! # One point-measure representative works simultaneously for all real times -/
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
instance mark_standard : StandardBorelSpace Mark := measurableSet_Ioc.standardBorel
instance seed_standard : StandardBorelSpace Seed := measurableSet_Ico.standardBorel
instance time_standard : StandardBorelSpace Span :=
  (measurableSet_Ici (a := (0:ℝ))).standardBorel

def representative (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    SectionOn (common d) (code ∘ S.points) (fun ω => S.Good ω ∧ ∀ i, code (S.points ω) i ≠ ⊤) :=
  Classical.choice (sectionOn_exists ((code_measurable d).comp (S.points_measurable hd))
    ((S.good_ae hd hJ hb).and (S.borel_input hd hJ hb).code_finite))

variable (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

def selectData (M : Measure (Point d)) : Space d := (S.representative hd hJ hb).pick (code M)

theorem select_ae [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}
    (p : PoissonInput μ M) :
    ∀ᵐ t ∂μ, S.Good (S.selectData hd hJ hb (M t)) ∧
      S.points (S.selectData hd hJ hb (M t)) = M t := by
  let L := S.representative hd hJ hb
  have he : (code ∘ S.points) '' L.domain ∈ ae (μ.map (code ∘ M)) := by
    rw [p.code_law (S.borel_input hd hJ hb)]
    refine (ae_map_iff ((code_measurable d).comp (S.points_measurable hd)).aemeasurable L.image).mpr ?_
    filter_upwards [L.full] with x hx
    exact ⟨x,hx,rfl⟩
  filter_upwards [ae_of_ae_map ((code_measurable d).comp p.1).aemeasurable he] with t ht
  obtain ⟨hx,h⟩ := L.keeps (code (M t)) ht
  exact ⟨(L.good _ hx).1,code_inj (L.good _ hx).2 h⟩

end Schedule
end ClockGrid
end
end IsingStability.Stopped
