import ClockGridSeed

/-! # Finite grids of absolute times in descending order -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

def origin : Span := ⟨0, le_rfl⟩
def gap (t u : Span) : Span := ⟨max 0 (u.val-t.val),le_max_left _ _⟩

def top : List Span → Span
  | [] => origin
  | a :: _ => a

def valid : List Span → Prop
  | [] => True
  | a :: l => valid l ∧ (top l).val < a.val

def seen (t : Span) : List Span → Prop
  | [] => t = origin
  | a :: l => t = a ∨ seen t l

theorem seen_top (l : List Span) : seen (top l) l := by
  cases l with
  | nil => rfl
  | cons a l => exact Or.inl rfl

theorem seen_le {t : Span} {l : List Span} (hl : valid l) (ht : seen t l) :
    t.val ≤ (top l).val := by
  induction l with
  | nil => rw [show t = origin from ht]; exact le_rfl
  | cons a l ih =>
    rcases (show t = a ∨ seen t l from ht) with rfl|h
    · exact le_rfl
    exact (ih hl.1 h).trans hl.2.le

theorem gap_sum {a b c : Span} (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    joinSpan (gap a b) (gap b c) = gap a c := by
  apply Subtype.ext
  dsimp [joinSpan,gap]
  rw [max_eq_right (sub_nonneg.mpr hab),max_eq_right (sub_nonneg.mpr hbc),
    max_eq_right (sub_nonneg.mpr (hab.trans hbc))]
  ring

abbrev Shot (d : ℕ) (J h β : ℝ) (R : ℕ) := ClockAtom (ClockCube d R) (clockBins d J h β)

variable (d : ℕ) (J h β : ℝ)

def past : List Span → ClockPast d J h β
  | [] => initial d J h β origin
  | a :: l => (past l).advance (gap (top l) a)

def shot : ∀ (l : List Span) (R : ℕ), (past d J h β l).Atom R → Span → Shot d J h β R
  | [], _, z, _ => z
  | a :: l, R, z, t => if t.val = a.val then
    clockMerged _ (shot l R z.1 (top l), z.2) else shot l R z.1 t

theorem top_shot (a : Span) (l : List Span) (R : ℕ) (z : (past d J h β (a::l)).Atom R) :
    shot d J h β (a::l) R z a = clockMerged _ (shot d J h β l R z.1 (top l), z.2) := by
  rw [shot,ite_eq_left rfl]

theorem earlier_shot {a t : Span} {l : List Span} (hl : valid (a::l)) (ht : seen t l)
    (R : ℕ) (z : (past d J h β (a::l)).Atom R) :
    shot d J h β (a::l) R z t = shot d J h β l R z.1 t := by
  rw [shot,ite_eq_right (ne_of_lt ((seen_le hl.1 ht).trans_lt hl.2))]

theorem terminal_shot (l : List Span) (R : ℕ) (z : (past d J h β l).Atom R) :
    (shot d J h β l R z (top l)).2 = (past d J h β l).terminal R z := by
  cases l with
  | nil => rfl
  | cons a l => rw [top,top_shot]; rfl

end ClockGrid
end
end IsingStability.Stopped

