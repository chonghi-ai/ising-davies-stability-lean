import IncrementGrid
import IncrementWord

/-! # Two cuts recover the fresh coordinate on a refined grid -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}

namespace Schedule
variable (S : Schedule d J h β) {I X Y : Type} [Fintype I]

def withEnds (x : I → Span) (a b : Span) : Option (Option I) → Span
  | none => b
  | some none => a
  | some (some i) => x i

def readEnds (f : (I → Shot d J h β R) → X) (g : Record d J h β R → Y)
    (m : Option (Option I) → Shot d J h β R) : X × Y :=
  (f (fun i => m (some (some i))),g (suffix (m (some none)).1 (m none).1))

omit [Fintype I] in
theorem withEnds_seen {x : I → Span} {l : List Span} (hx : ∀ i, seen (x i) l) (b : Span) :
    ∀ i, seen (withEnds x (top l) b i) (b::l)
  | none => Or.inl rfl
  | some none => Or.inr (seen_top l)
  | some (some i) => Or.inr (hx i)

omit [Fintype I] in
theorem readEnds_eq {x : I → Span} {l : List Span} {b : Span} (hl : valid (b::l))
    (hx : ∀ i, seen (x i) l) (f : (I → Shot d J h β R) → X) (g : Record d J h β R → Y) :
    readEnds f g ∘ snapshots (withEnds x (top l) b) (b::l) =
    fun z => (f (snapshots x l z.1),g z.2.1) := by
  funext z
  apply Prod.ext
  · change f (fun i => shot d J h β (b::l) R z (x i)) = f _
    exact congrArg f (funext fun i => earlier_shot d J h β hl (hx i) R z)
  · change g (suffix (shot d J h β (b::l) R z (top l)).1
      (shot d J h β (b::l) R z b).1) = g _
    rw [earlier_shot d J h β hl (seen_top l),top_shot]
    exact congrArg g (suffix_concat _ _)

omit [Fintype I] in
theorem readEnds_mass {x : I → Span} {l : List Span} {b : Span} (hl : valid (b::l))
    (hx : ∀ i, seen (x i) l) (f : (I → Shot d J h β R) → X) (g : Record d J h β R → Y) :
    pushMass (readEnds f g ∘ snapshots (withEnds x (top l) b) (b::l))
      ((past d J h β (b::l)).mass R) =
    fun p => pushMass (f ∘ snapshots x l) ((past d J h β l).mass R) p.1 *
      pushMass g (clockRecordWeight _ (b.val-(top l).val)) p.2 := by
  rw [readEnds_eq hl hx]
  have e := step_record (past d J h β l) (gap (top l) b) R (f ∘ snapshots x l) g
  have he : (gap (top l) b).val = b.val-(top l).val := max_eq_right (sub_nonneg.mpr hl.2.le)
  rw [he] at e
  exact e

end Schedule

end ClockGrid
end
end IsingStability.Stopped
