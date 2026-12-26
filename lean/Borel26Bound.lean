import Borel26Grid
import Borel26Stable
import Borel26Strips

/-! # Product Poisson atom law on all disjoint bounded Borel sets -/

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

variable (S : Schedule d J h β) [Fintype K]

theorem box_cut_atoms (hd : 0 < d) (R : ℕ) (T : Span) (B : K → Set (Point d))
    (hm : ∀ k, CutSet (B k)) (c : K → ℕ) :
    common d {ω | ∀ k, S.points ω (cellBox d R T ∩ isolate B k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (cellBox d R T ∩ isolate B k)).toReal
        (c k)) := by
  obtain ⟨s,hs⟩ := isolate_cuts hm
  obtain ⟨N,u,hu,h₀,rfl,hr⟩ := covering_grid s T
  have hm' := isolate_measurable (fun k => (hm k).1)
  have aux := S.strips_atoms hd (fun i => hu (Nat.le_succ i.val)) (grid_separated u hu N)
    (onGrid R u (isolate B)) (onGrid_disjoint R u (isolate_disjoint B)) (onGrid_meas R u hm') c
  have he := funext (grid_strips (R := R) (N := N) hu h₀ hr hs)
  rw [← he] at aux
  exact aux

theorem box_isolate_atoms (hd : 0 < d) (R : ℕ) (T : Span) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (c : K → ℕ) :
    common d {ω | ∀ k, S.points ω (cellBox d R T ∩ isolate B k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (cellBox d R T ∩ isolate B k)).toReal
        (c k)) := by
  refine temporal_finite (fun A =>
    common d {ω | ∀ k, S.points ω (cellBox d R T ∩ isolate A k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (cellBox d R T ∩ isolate A k)).toReal
        (c k))) (fun A h => S.box_cut_atoms hd R T A h c) ?_ B hm
  intro A C ha hc ih he
  have h (p : Point d) : ∀ᶠ i in atTop, ∀ k, p ∈ isolate (C i) k ↔ p ∈ isolate A k :=
    (he p).mono (fun _ h => isolate_iff h)
  have hC := fun i => isolate_measurable (hc i)
  have hA := isolate_measurable ha
  exact tendsto_nhds_unique
    ((S.bounded_counts_tendsto hd R T _ _ hC hA h c).congr ih)
    (bounded_intensity_tendsto R T _ _ hC hA h c)

theorem box_atoms (hd : 0 < d) (R : ℕ) (T : Span) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hdj : Pairwise (Function.onFun Disjoint B))
    (hb : ∀ k, B k ⊆ cellBox d R T) (c : K → ℕ) :
    common d {ω | ∀ k, S.points ω (B k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (B k)).toReal (c k)) := by
  have h := S.box_isolate_atoms hd R T B hm c
  rw [isolate_eq hdj] at h
  simpa only [Set.inter_eq_self_of_subset_right (hb _)] using h

end Schedule
end ClockGrid
end
end IsingStability.Stopped
