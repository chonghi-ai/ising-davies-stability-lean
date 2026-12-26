import MarkCountTotal

/-! # Counts on disjoint unions of Borel mark sections over finite time slabs -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}


namespace Schedule
variable (S : Schedule d J h β) [Fintype I] [Fintype K]
    {a b : I → Span} {r : I → ℕ}

theorem unions_poisson (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (hdj : ∀ i x, Pairwise (Function.onFun Disjoint (fun k => E i k x)))
    (hm : ∀ i k x, MeasurableSet (E i k x)) (c : K → ℕ) :
    MeasurableSet {ω | ∀ k, (∑ i, markedCount (E i k)
      (S.markedRings (r i) (a i) (b i) ω)) = c k} ∧
    common d {ω | ∀ k, (∑ i, markedCount (E i k)
      (S.markedRings (r i) (a i) (b i) ω)) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight
        (∑ i, ((b i).val-(a i).val) * markArea (E i k)) (c k)) := by
  classical
  let _ : ∀ k, Fintype (Alloc I (c k)) := fun k => allocationFinite I (c k)
  let y (ω : Space d) (i : I) (k : K) :=
    markedCount (E i k) (S.markedRings (r i) (a i) (b i) ω)
  let A (v : ∀ k, Alloc I (c k)) := {ω | ∀ i k, y ω i k = (v k).val i}
  have ha (v : ∀ k, Alloc I (c k)) := S.marked_poisson hd hab hs E hdj hm
    (fun i k => (v k).val i)
  have eq : {ω | ∀ k, (∑ i, y ω i k) = c k} = ⋃ v, A v := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,A]
    constructor
    · exact fun h => ⟨fun k => ⟨fun i => y ω i k,h k⟩,fun _ _ => rfl⟩
    rintro ⟨v,hv⟩ k
    simp_rw [hv]
    exact (v k).property
  have ds : Pairwise (Function.onFun Disjoint A) := by
    intro v w h
    exact Set.disjoint_left.mpr fun _ hv hw => h (funext fun k => Subtype.ext
      (funext fun i => (hv i k).symm.trans (hw i k)))
  let ρ (k : K) (i : I) := ((b i).val-(a i).val) * markArea (E i k)
  have hρ (k : K) (i : I) : 0 ≤ ρ k i := mul_nonneg
    (sub_nonneg.mpr (show (a i).val ≤ (b i).val from hab i)) (markArea_nonneg _)
  rw [eq,measure_iUnion ds (fun v => (ha v).1),tsum_fintype]
  refine ⟨MeasurableSet.iUnion fun v => (ha v).1,?_⟩
  change _ = ∏ k, ENNReal.ofReal (poissonWeight (∑ i, ρ k i) (c k))
  simp_rw [← poisson_superposition _ (hρ _) (c _)]
  rw [Fintype.prod_sum]
  apply Fintype.sum_congr
  intro v
  exact (ha v).2.trans Finset.prod_comm

end Schedule

end ClockGrid
end
end IsingStability.Stopped

