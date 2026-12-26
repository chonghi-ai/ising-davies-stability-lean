import MarkCountCut

/-! # Marked Poisson law for a disjoint family with arbitrary overlaps among time projections -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}

/-- The time component is open on the left. Mark sections are site dependent. -/
def markBox (a b : Span) (E : ClockCube d R → Set Mark) : Set (Span × ClockCube d R × Mark) :=
  {z | z.1 ∈ Set.Ioc a b ∧ z.2.2 ∈ E z.2.1}

namespace Schedule
variable (S : Schedule d J h β) [Fintype K]

theorem disjoint_poisson (hd : 0 < d) (a b : K → Span) (hab : ∀ k, a k ≤ b k)
    (E : K → ClockCube d R → Set Mark)
    (hdj : Pairwise (Function.onFun Disjoint (fun k => markBox (a k) (b k) (E k))))
    (hm : ∀ k x, MeasurableSet (E k x)) (c : K → ℕ) :
    MeasurableSet {ω | ∀ k, markedCount (E k) (S.markedRings R (a k) (b k) ω) = c k} ∧
    common d {ω | ∀ k, markedCount (E k) (S.markedRings R (a k) (b k) ω) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight
        (((b k).val-(a k).val) * markArea (E k)) (c k)) := by
  obtain ⟨N,u,p,q,hu,hlt,hpq,hq,ha,hb⟩ := markGrid a b hab
  let F (i : Fin N) (k : K) := slab (p k) (q k) i (E k)
  have hf (i : Fin N) (k : K) (x : ClockCube d R) : MeasurableSet (F i k x) := by
    unfold F slab
    split
    · exact hm _ _
    · exact MeasurableSet.empty
  have hbox (i : Fin N) (k : K) (x : ClockCube d R) (v : Mark) (hv : v ∈ F i k x) :
      (u (i.val+1),x,v) ∈ markBox (a k) (b k) (E k) := by
    unfold F slab at hv
    split at hv
    · rename_i hij
      refine ⟨⟨?_,?_⟩,hv⟩
      · rw [← ha]
        exact hlt _ _ (by omega) (by have := hq k; omega)
      · rw [← hb]
        exact hu hij.2
    · exact False.elim hv
  have hdis (i : Fin N) (x : ClockCube d R) :
      Pairwise (Function.onFun Disjoint (fun k => F i k x)) :=
    fun _ _ h => Set.disjoint_left.mpr fun v hv hw =>
      Set.disjoint_left.mp (hdj h) (hbox i _ x v hv) (hbox i _ x v hw)
  have law := S.unions_poisson hd (fun i => hu (Nat.le_succ i.val))
    (grid_separated u hu N) F hdis hf c
  simp only [F,S.grid_count u hu (hpq _) (hq _).le,
    grid_area u (hpq _) (hq _).le,ha,hb] at law
  exact law

end Schedule

end ClockGrid
end
end IsingStability.Stopped

