import Cone25Limit
import ArrivalSegment

/-! # Single-site heat update at every actual arrival of the lattice process -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
open UniformMark

namespace Schedule
variable (S : Schedule d J h β) {ω : Space d} {k : RingKey d} {a b : Span}

theorem arrival_window_nonempty (ht : S.Recurrent ω.1)
    (x : ClockCube d R) (hx : k.1 = latticeSite x) (hab : a < S.arrival k ω.1) :
    0 < (S.rings R a (S.arrival k ω.1) ω.1).1 := by
  have hp := S.timedWord_contains (ω := ω) ht hab.le hx ⟨hab,le_rfl⟩
  rw [← S.timedWord_length]
  exact List.length_pos_of_mem hp

theorem previous_count (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1)
    (x : ClockCube d R) (hx : k.1 = latticeSite x) :
    ∃ u : Span, u < S.arrival k ω.1 ∧
      ∀ y : Span, u ≤ y → y < S.arrival k ω.1 →
      (S.rings R y (S.arrival k ω.1) ω.1).1 = 1 := by
  have hz := S.arrival_pos ht ho k
  have hp := S.arrival_window_nonempty (ω := ω) ht x hx hz
  have hn := S.size_add R ω.1 hz.le
  obtain ⟨u,hu⟩ := (ho R).2 (S.arrival k ω.1) (S.sizeAt R ω.1 (S.arrival k ω.1) - 1)
    (Nat.sub_le _ _)
  have hl : u < S.arrival k ω.1 := lt_of_not_ge fun h =>
    (show S.sizeAt R ω.1 u < S.sizeAt R ω.1 (S.arrival k ω.1) by omega).not_ge
      (S.size_mono R ω.1 h)
  refine ⟨u,hl,fun y hy hy' => ?_⟩
  have hy₁ := S.size_mono R ω.1 hy
  have hy₂ := S.size_add R ω.1 hy'.le
  have hy₃ := S.arrival_window_nonempty (ω := ω) ht x hx hy'
  omega

theorem singleton_form {A : Type} {s : Finset ℝ} (w : ClockRecord A s) (hw : w.1 = 1) :
    ∃ i m, w = clockAppend s (clockEmpty _) i m := by
  rcases w with ⟨n,u,v⟩
  change n = 1 at hw
  subst n
  refine ⟨u 0,v 0,?_⟩
  have hu : u = Fin.snoc (Fin.elim0 : Fin 0 → A) (u 0) := by
    funext i
    rw [Subsingleton.elim i (Fin.last 0),Fin.snoc_last]
    rfl
  have hv : v = Fin.snoc (Fin.elim0 : Fin 0 → ↥s) (v 0) := by
    funext i
    rw [Subsingleton.elim i (Fin.last 0),Fin.snoc_last]
    rfl
  exact congrArg₂ (fun f g => (⟨1,f,g⟩ : ClockRecord A s)) hu hv

theorem arrival_step (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1)
    (hc : ∀ R x, Clean (S.cube R ω.1 x).1) (k : RingKey d) :
    ∃ u : Span, u < S.arrival k ω.1 ∧ ∀ y : Span, u ≤ y → y < S.arrival k ω.1 →
      ∀ c, S.latticeSpin ω.1 (S.arrival k ω.1) c k.1 =
        decide ((S.markAt k ω).val ≤ latticeProb J h β k.1 (S.latticeSpin ω.1 y c)) := by
  let i := innerSite k.1
  have hi : k.1 = latticeSite i := (innerSite_lattice _).symm
  obtain ⟨u,hu,hh⟩ := S.previous_count (ω := ω) ht ho i hi
  refine ⟨u,hu,fun y hy hy' c => ?_⟩
  obtain ⟨j,m,he⟩ := singleton_form _ (hh y hy hy')
  have hw := S.timedWord_contains (ω := ω) ht hy'.le hi ⟨hy',le_rfl⟩
  change (_,_,_,_) ∈ S.rawRings _ _ _ _ _ at hw
  rw [S.actual_entry j m he] at hw
  simp only [List.mem_singleton,Prod.mk.injEq] at hw
  obtain ⟨rfl,_,_,hm⟩ := hw
  have hd := innerSite_depth k.1
  have hv := S.one_ring hy'.le _ _ he hd c i (Nat.lt_succ_of_lt hd) (hc _ _) ω.2
  rw [← hm,← hi,heatRing,Function.update_self] at hv
  exact hv

end Schedule

end ClockGrid
end
end IsingStability.Stopped

