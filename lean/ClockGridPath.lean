import ClockGridFollow

/-! # Path consistency and a simultaneous variation bound -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

theorem follows_shot {R : ℕ} {a b : Span} {l : List Span} (hl : valid l) (ha : seen a l)
    (hb : seen b l) (hab : a.val ≤ b.val) (z : (past d J h β l).Atom R)
    (hz : 0 < (past d J h β l).mass R z) :
    Follows (shot d J h β l R z a) (shot d J h β l R z b) := by
  induction l generalizing b with
  | nil => exact Follows.refl _
  | cons c l ih =>
    have hm := (step_valid (past d J h β l) (gap (top l) c) z hz).1
    rcases (show b = c ∨ seen b l from hb) with rfl|hb
    · rcases (show a = b ∨ seen a l from ha) with rfl|ha
      · exact Follows.refl _
      rw [earlier_shot d J h β hl ha]
      exact (ih hl.1 ha (seen_top _) (seen_le hl.1 ha) z.1 hm).trans
        (last_follows z hz)
    have ha' := below_cut ha (hab.trans_lt (past_lt hl hb))
    rw [earlier_shot d J h β hl ha',earlier_shot d J h β hl hb]
    exact ih hl.1 ha' hb hab z.1 hm

namespace Schedule
variable (S : Schedule d J h β)

theorem follows (R : ℕ) (t : Seed) {q r : Time} (hqr : q ≤ r) :
    Follows (S.sample R q t) (S.sample R r t) := by
  obtain ⟨n,⟨hn,hq⟩,_,hr⟩ := ((S.cofinal R q).and (S.cofinal R r)).exists
  rw [S.sample_eq hn q hq,S.sample_eq hn r hr]
  have hu : (asSpan q).val ≤ (asSpan r).val :=
    Rat.cast_le.mpr (show q.val ≤ r.val from hqr)
  exact follows_shot (S.ok n) hq hr hu _ (S.atom_pos _ _ _ _)

def count (R : ℕ) (t : Seed) (q : Time) := (S.sample R q t).1.1

theorem count_mono (R : ℕ) (t : Seed) : Monotone (S.count R t) :=
  fun _ _ h => (S.follows R t h).ordered.1

abbrev Active (d R : ℕ) := {i : ClockCube d R // torusDepth (clockCentre d R) i < R+1}

def localState (R : ℕ) (t : Seed) (q : Time) :=
  ((S.sample R q t).1,fun (v : Bool) (i : Active d R) => (S.sample R q t).2 v i.val)

theorem same {R : ℕ} {t : Seed} {q r : Time} (hr : S.count R t q = S.count R t r) :
    S.localState R t q = S.localState R t r := by
  have he (a b) (hab : a ≤ b) (hn : S.count R t a = S.count R t b) :
      S.localState R t a = S.localState R t b := by
    obtain ⟨e,hx⟩ := (S.follows R t hab).ordered.2 hn
    exact Prod.ext e (funext fun v => funext fun i => hx i.val i.property v)
  rcases le_total q r with h|h
  · exact he q r h hr
  exact (he r q h hr.symm).symm

end Schedule

end ClockGrid
end
end IsingStability.Stopped

