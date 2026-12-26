import MarkCountDisjoint

/-! # Joint pushforward to the product of independent Poisson count distributions -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}

/-- The nonnegative clipping affects only inputs outside the physical domain. -/
def markPoisson (ρ : ℝ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (poissonWeight (max ρ 0) n) • Measure.dirac n

theorem markPoisson_atom (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    markPoisson ρ {n} = ENNReal.ofReal (poissonWeight ρ n) := by
  rw [markPoisson,max_eq_left hρ]
  exact Measure.sum_smul_dirac_singleton

theorem markPoisson_prob (ρ : ℝ) : IsProbabilityMeasure (markPoisson ρ) where
  measure_univ := by
    rw [markPoisson,Measure.sum_apply _ MeasurableSet.univ]
    simpa only [smul_apply,smul_eq_mul,measure_univ,mul_one] using
      poisson_mass_sum (max ρ 0) (le_max_right _ _)

variable [Fintype K] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem poisson_product (ρ : K → ℝ) (hρ : ∀ k, 0 ≤ ρ k)
    (f : Ω → K → ℕ) (hf : ∀ c : K → ℕ, MeasurableSet {ω | ∀ k, f ω k = c k} ∧
      μ {ω | ∀ k, f ω k = c k} = ∏ k, ENNReal.ofReal (poissonWeight (ρ k) (c k))) :
    Measurable f ∧ μ.map f = Measure.pi (fun k => markPoisson (ρ k)) := by
  classical
  have he (c : K → ℕ) : f ⁻¹' {c} = {ω | ∀ k, f ω k = c k} := by ext ω; simp [funext_iff]
  have hm : Measurable f := measurable_to_countable fun ω => by rw [he]; exact (hf _).1
  refine ⟨hm,Measure.ext_of_singleton fun c => ?_⟩
  let _ : ∀ k, IsProbabilityMeasure (markPoisson (ρ k)) := fun _ => markPoisson_prob _
  rw [Measure.map_apply hm (measurableSet_singleton c),he,(hf c).2,Measure.pi_singleton]
  exact Finset.prod_congr rfl fun k _ => (markPoisson_atom _ (hρ k) _).symm

namespace Schedule
variable (S : Schedule d J h β)

theorem disjoint_law (hd : 0 < d) (a b : K → Span) (hab : ∀ k, a k ≤ b k)
    (E : K → ClockCube d R → Set Mark)
    (hdj : Pairwise (Function.onFun Disjoint (fun k => markBox (a k) (b k) (E k))))
    (hm : ∀ k x, MeasurableSet (E k x)) :
    let X := fun (ω : Space d) k => markedCount (E k) (S.markedRings R (a k) (b k) ω)
    Measurable X ∧ (common d).map X = Measure.pi
      (fun k => markPoisson (((b k).val-(a k).val) * markArea (E k))) :=
  poisson_product _ (fun k => mul_nonneg
    (sub_nonneg.mpr (show (a k).val ≤ (b k).val from hab k)) (markArea_nonneg _))
    _ (S.disjoint_poisson hd a b hab E hdj hm)

/-- Transfer to actual counts of any reconstructed measure on the same sample space. -/
theorem disjoint_law_ae (hd : 0 < d) (a b : K → Span) (hab : ∀ k, a k ≤ b k)
    (E : K → ClockCube d R → Set Mark)
    (hdj : Pairwise (Function.onFun Disjoint (fun k => markBox (a k) (b k) (E k))))
    (hm : ∀ k x, MeasurableSet (E k x)) (X : Space d → K → ℕ)
    (hX : ∀ᵐ ω ∂common d, ∀ k, X ω k =
      markedCount (E k) (S.markedRings R (a k) (b k) ω)) :
    AEMeasurable X (common d) ∧ (common d).map X = Measure.pi
      (fun k => markPoisson (((b k).val-(a k).val) * markArea (E k))) := by
  have law := S.disjoint_law hd a b hab E hdj hm
  have he : X =ᵐ[common d] fun ω k => markedCount (E k) (S.markedRings R (a k) (b k) ω) :=
    hX.mono fun _ h => funext h
  exact ⟨law.1.aemeasurable.congr he.symm,(Measure.map_congr he).trans law.2⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

