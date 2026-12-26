import ClockGridCover
import ClockGridExceptional

/-! # Common real-time interpolation on every finite active window -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

namespace Schedule
variable (S : Schedule d J h β)

abbrev Local (d : ℕ) (J h β : ℝ) (R : ℕ) :=
  ClockRecord (ClockCube d R) (clockBins d J h β) × (Bool → Active d R → Bool)

def path (R : ℕ) (t : Seed) (x : Span) : Local d J h β R :=
  right (S.count_mono R t) (fun _ _ h => S.same h) x.val x.property

theorem path_germ (R : ℕ) (t : Seed) (x : Span) :
    ∃ r, x.val < r ∧ ∀ q, x.val < stamp q → stamp q < r →
      S.localState R t q = S.path R t x :=
  right_spec (S.count_mono R t) (fun _ _ h => S.same h) _ _

theorem path_right (R : ℕ) (t : Seed) (x : Span) :
    ∃ r, x.val < r ∧ ∀ y : Span, x.val ≤ y.val → y.val < r → S.path R t y = S.path R t x := by
  obtain ⟨r,hr,he⟩ := right_piece (S.count_mono R t) (fun _ _ h => S.same h) x.val x.property
  exact ⟨r,hr,fun y hy hu => he y.val hy hu⟩

theorem path_left (R : ℕ) (t : Seed) (x : Span) (hx : 0 < x.val) :
    ∃ (a : Local d J h β R) (l : ℝ), 0 ≤ l ∧ l < x.val ∧ ∀ y : Span,
      l < y.val → y.val < x.val → S.path R t y = a := by
  obtain ⟨a,l,hn,hl,he⟩ := left_piece (S.count_mono R t) (fun _ _ h => S.same h) x.val hx
  exact ⟨a,l,hn,hl,fun y => he y.val y.property⟩

theorem path_match {t : Seed} (ht : ¬ S.exceptional t) (R : ℕ) (q : Time) :
    S.path R t (asSpan q) = S.localState R t q := by
  obtain ⟨r,hr,he⟩ := S.flat_at ht R q
  exact right_eq (S.count_mono R t) (fun _ _ h => S.same h) _ (stamp_mono.mpr hr)
    (fun p hp hu => he p (stamp_mono.mp hp).le (stamp_mono.mp hu).le)

theorem path_unique {t : Seed} (ht : ¬ S.exceptional t) (R : ℕ)
    (p : Span → Local d J h β R)
    (hp : ∀ x : Span, ∃ r, x.val < r ∧ ∀ y : Span, x.val ≤ y.val → y.val < r → p y = p x)
    (hm : ∀ q, p (asSpan q) = S.localState R t q) : p = S.path R t := by
  funext x
  obtain ⟨r,hr,he⟩ := hp x
  obtain ⟨s,hs,hg⟩ := S.path_right R t x
  obtain ⟨q,hq,hq'⟩ := between_times x.property (lt_min hr hs)
  exact (he _ hq.le (lt_min_iff.mp hq').1).symm.trans
    ((hm q).trans ((S.path_match ht R q).symm.trans (hg _ hq.le (lt_min_iff.mp hq').2)))

end Schedule

end ClockGrid
end
end IsingStability.Stopped

