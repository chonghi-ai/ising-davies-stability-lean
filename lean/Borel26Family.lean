import Borel26Temporal

/-! # Simultaneous induction on finite Borel families, including overlapping approximants -/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {K I : Type}

namespace Schedule

theorem temporal_finite [Fintype K] (P : (K → Set (Point d)) → Prop)
    (hstep : ∀ B, (∀ k, CutSet (B k)) → P B)
    (hlim : ∀ (B : K → Set (Point d)) (C : ℕ → K → Set (Point d)), (∀ k, MeasurableSet (B k)) → (∀ i : ℕ, ∀ k, MeasurableSet (C i k)) →
      (∀ i, P (C i)) → (∀ p, ∀ᶠ i in atTop, ∀ k, p ∈ C i k ↔ p ∈ B k) → P B)
    (B : K → Set (Point d)) (hm : ∀ k, MeasurableSet (B k)) : P B := by
  classical
  have aux (s : Finset K) (F : K → Set (Point d)) (hf : ∀ k, MeasurableSet (F k))
      (hs : ∀ k, k ∉ s → CutSet (F k)) : P F := by
    induction s using Finset.induction generalizing F with
    | empty => exact hstep _ (fun k => hs k (by simp))
    | @insert k s _ ih =>
      let g (A : Set (Point d)) (j : K) := if j = k then A else F j
      have hmeas (A : Set (Point d)) (ha : MeasurableSet A) (j : K) :
          MeasurableSet (g A j) := by unfold g; split <;> [exact ha; exact hf j]
      have claim (A : Set (Point d)) (ha : Temporal A) : P (g A) := by
        induction ha with
        | basic A ha =>
          refine ih _ (hmeas _ ha.1) ?_
          intro j hj
          unfold g
          split
          · exact ha
          rename_i h
          exact hs j (by simp [h,hj])
        | limit A T hT he ht =>
          refine hlim _ (fun i => g (T i)) (hmeas _ (temporal_meas (.limit A T hT he)))
            (fun i => hmeas _ (temporal_meas (hT i))) ht ?_
          intro p
          filter_upwards [he p] with i hi j
          unfold g
          split <;> [exact hi; exact Iff.rfl]
      have eq : g (F k) = F := by
        funext j
        unfold g
        split
        · rename_i h
          rw [h]
        rfl
      exact eq ▸ claim _ (temporal_borel (hf k))
  exact aux Finset.univ B hm (fun k h => (h (Finset.mem_univ k)).elim)

def isolate (B : K → Set (Point d)) (k : K) : Set (Point d) :=
  {p | p ∈ B k ∧ ∀ j, j ≠ k → p ∉ B j}

theorem isolate_measurable [Fintype K] {B : K → Set (Point d)} (hb : ∀ k, MeasurableSet (B k))
    (k : K) : MeasurableSet (isolate B k) := by
  unfold isolate
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (hb _).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hb j).compl)

theorem isolate_disjoint (B : K → Set (Point d)) :
    Pairwise (Function.onFun Disjoint (isolate B)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hj.2 _ hij hi.1

theorem isolate_eq {B : K → Set (Point d)} (hb : Pairwise (Function.onFun Disjoint B)) :
    isolate B = B := by
  funext k
  ext p
  exact ⟨fun h => h.1,fun h => ⟨h,fun j hj h' => Set.disjoint_left.mp (hb hj) h' h⟩⟩

theorem isolate_iff {B C : K → Set (Point d)} {p q : Point d}
    (h : ∀ k, p ∈ B k ↔ q ∈ C k) (k : K) : p ∈ isolate B k ↔ q ∈ isolate C k :=
  and_congr (h k) (forall_congr' fun j => imp_congr_right fun _ => not_congr (h j))

theorem isolate_cuts [Fintype K] {B : K → Set (Point d)} (hb : ∀ k, CutSet (B k)) :
    ∃ s : Finset Span, ∀ t u : Span, (∀ r ∈ s, t ≤ r ↔ u ≤ r) →
      ∀ y k, (t,y) ∈ isolate B k ↔ (u,y) ∈ isolate B k := by
  classical
  choose r hr using fun i => (hb i).2
  refine ⟨Finset.univ.biUnion r,fun t u h y => isolate_iff ?_⟩
  exact fun k => hr k t u (fun x hx => h x (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,hx⟩)) y

end Schedule
end ClockGrid
end
end IsingStability.Stopped
