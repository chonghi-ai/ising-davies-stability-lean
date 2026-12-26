import Exhaust26Product
import Mathlib.MeasureTheory.Constructions.Projective

/-! # Joint laws for overlapping Borel tests from disjoint atoms -/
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
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M : Ω → Measure (Point d)} {N : Ω' → Measure (Point d)} [Fintype K]

theorem disjoint_law (p : PoissonInput μ M) (q : PoissonInput ν N) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hj : Pairwise (Function.onFun Disjoint B))
    (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    μ.map (fun ω k => M ω (B k)) = ν.map (fun ω k => N ω (B k)) := by
  let g (f : K → ℕ) := fun k => (f k : ℝ≥0∞)
  have hg : Measurable g := measurable_of_countable _
  obtain ⟨hp,ep⟩ := p.product B hm hj hf
  obtain ⟨hq,eq⟩ := q.product B hm hj hf
  have he := congrArg (fun r => Measure.map g r) (ep.trans eq.symm)
  simp only [Measure.map_map hg hp,Measure.map_map hg hq] at he
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr (fun k => p.integer (hm k) (hf k))] with ω h
    exact funext h
  filter_upwards [ae_all_iff.mpr (fun k => q.integer (hm k) (hf k))] with ω h
  exact (funext h).symm

theorem tests (p : PoissonInput μ M) (q : PoissonInput ν N) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    μ.map (fun ω k => M ω (B k)) = ν.map (fun ω k => N ω (B k)) := by
  classical
  let D (s : K → Bool) := (⋃ k, B k) ∩ ⋂ k, (if s k then B k else (B k)ᶜ)
  have hD (s) : MeasurableSet (D s) := by
    refine (MeasurableSet.iUnion hm).inter (MeasurableSet.iInter fun k => ?_)
    split <;> simp [hm]
  have hmem (s) (x) : x ∈ D s ↔ (∃ k, x ∈ B k) ∧ ∀ k, s k = true ↔ x ∈ B k := by
    simp only [D,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_iInter]
    apply and_congr_right
    intro _
    exact forall_congr' fun k => by cases s k <;> simp
  have hj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    refine hij (funext fun k => ?_)
    have he := ((hmem i x).mp hi).2 k |>.trans (((hmem j x).mp hj).2 k).symm
    exact Bool.eq_iff_iff.mpr he
  have hf' (s) : intensity d (D s) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt
      ((measure_iUnion_le B).trans_lt (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr (fun k _ => (hf k).lt_top)))).ne
  let g (f : (K → Bool) → ℝ≥0∞) (k : K) :=
    ∑ s : K → Bool, if s k then f s else 0
  have hg : Measurable g := by
    refine Measurable.of_eval fun k => Finset.measurable_fun_sum _ fun s _ => ?_
    by_cases h : s k = true
    · simpa [h] using (measurable_pi_apply (X := fun _ : K → Bool => ℝ≥0∞) s)
    simp [h]
  have hr (P : Measure (Point d)) (k : K) : g (fun s => P (D s)) k = P (B k) := by
    let A (s : K → Bool) := if s k then D s else ∅
    have ha (s) : A s ⊆ D s := by unfold A; split <;> simp
    have eq : B k = ⋃ s, A s := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · intro hx
        refine ⟨fun i => decide (x ∈ B i),?_⟩
        simp [A,hx,hmem]
        exact ⟨k,hx⟩
      rintro ⟨s,hs⟩
      unfold A at hs
      split at hs
      · exact ((hmem s x).mp hs).2 k |>.mp (by assumption)
      exact False.elim hs
    rw [eq,measure_iUnion (fun i j h => (hj h).mono (ha i) (ha j))
      (fun s => by unfold A; split <;> simp [hD]),tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold A
    split <;> simp
  have hx : Measurable (fun ω s => M ω (D s)) :=
    Measurable.of_eval fun s => (Measure.measurable_coe (hD s)).comp p.1
  have hy : Measurable (fun ω s => N ω (D s)) :=
    Measurable.of_eval fun s => (Measure.measurable_coe (hD s)).comp q.1
  have em : (fun ω k => M ω (B k)) = g ∘ fun ω s => M ω (D s) :=
    funext fun ω => (funext (hr (M ω))).symm
  have en : (fun ω k => N ω (B k)) = g ∘ fun ω s => N ω (D s) :=
    funext fun ω => (funext (hr (N ω))).symm
  rw [em,en,← Measure.map_map hg hx,← Measure.map_map hg hy,p.disjoint_law q D hD hj hf']

end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
