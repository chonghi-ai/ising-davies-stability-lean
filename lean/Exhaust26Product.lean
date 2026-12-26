import Exhaust26Limit

/-! # Integer support and the exact product law for all Borel tests -/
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


namespace PoissonInput
variable [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}

theorem integer (p : PoissonInput μ M) {A : Set (Point d)} (hm : MeasurableSet A)
    (hf : intensity d A ≠ ⊤) :
    ∀ᵐ ω ∂μ, M ω A = (↑⌊(M ω A).toReal⌋₊ : ℝ≥0∞) := by
  let D (n : ℕ) := {ω | M ω A = n}
  have hd (n : ℕ) : MeasurableSet (D n) := (((Measure.measurable_coe hm).comp p.1).eq_const _).setOf
  have hj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun ω hi hj => hij ?_
    exact_mod_cast (show (i : ℝ≥0∞) = j from Eq.trans (Eq.symm hi) hj)
  have he (n : ℕ) : μ (D n) = ENNReal.ofReal (poissonWeight (intensity d A).toReal n) := by
    simpa [D] using p.2 Unit (fun _ => A) (fun _ => hm)
      (fun i j h => False.elim (h (Subsingleton.elim i j))) (fun _ => hf) (fun _ => n)
  have hu : (⋃ n, D n) ∈ ae μ := by
    rw [mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hd),measure_iUnion hj hd]
    simp only [he,poisson_mass_sum _ ENNReal.toReal_nonneg]
  filter_upwards [hu] with ω h
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  rw [show M ω A = (n : ℝ≥0∞) from hn,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem product [Fintype K] (p : PoissonInput μ M) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hj : Pairwise (Function.onFun Disjoint B))
    (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    let X := fun ω k => ⌊(M ω (B k)).toReal⌋₊
    Measurable X ∧ μ.map X = Measure.pi (fun k => markPoisson (intensity d (B k)).toReal) := by
  have mf : Measurable (Nat.floor : ℝ → ℕ) :=
    (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable
  apply poisson_product _ (fun _ => ENNReal.toReal_nonneg)
  intro c
  refine ⟨?_,(measure_congr ?_).trans (p.2 K B hm hj hf c)⟩
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => ((mf.comp
      (((Measure.measurable_coe (hm k)).comp p.1).ennreal_toReal)).eq_const _).setOf
  filter_upwards [ae_all_iff.mpr (fun k => p.integer (hm k) (hf k))] with ω h
  exact forall_congr' fun k => ⟨fun hk => (h k).trans (congrArg Nat.cast hk),
    fun hk => by simp only [hk,ENNReal.toReal_natCast,Nat.floor_natCast]⟩

end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
