import Reverse26Select

/-! # Uniqueness of the law on the full space of measures -/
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


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : Ω → Measure (Point d)}
    {N : Ω' → Measure (Point d)}

theorem PoissonInput.law (hd : 0 < d) (p : PoissonInput μ M) (q : PoissonInput ν N) :
    μ.map M = ν.map N := by
  obtain ⟨S⟩ := schedules hd (0:ℝ) 0 0
  let L := S.representative hd le_rfl le_rfl
  let g (y : Code d) := S.points (L.pick y)
  have hg : Measurable g := by
    intro A hA
    have hm := L.read ((code_measurable d).comp (S.points_measurable hd))
      (fun (_ : Unit) x => S.points x ∈ A)
      (((S.points_measurable hd).comp measurable_snd) hA)
      (fun _ _ _ hx _ he => by rw [code_inj hx.2 he])
    exact ((measurable_const (a := ())).prodMk measurable_id) hm
  have h₁ : (g ∘ code ∘ M) =ᵐ[μ] M :=
    (S.select_ae hd le_rfl le_rfl p).mono fun _ h => h.2
  have h₂ : (g ∘ code ∘ N) =ᵐ[ν] N :=
    (S.select_ae hd le_rfl le_rfl q).mono fun _ h => h.2
  rw [← Measure.map_congr h₁,← Measure.map_congr h₂,
    ← Measure.map_map hg ((code_measurable d).comp p.1),
    ← Measure.map_map hg ((code_measurable d).comp q.1),p.code_law q]

end Schedule
end ClockGrid
end
end IsingStability.Stopped
