import ClockGridSpace

/-! # Deleting an absolute observation strictly between two neighbouring times -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

def dropAt (H : ClockPast d J h β) (hd : 0 < d) (u v w : Span)
    (he : joinSpan u v = w) : Factor ((H.advance u).advance v) (H.advance w) := by
  subst w
  exact H.dropFactor hd u.property v.property (H.exists_step u.property).choose_spec
    ((H.advance u).exists_step v.property).choose_spec
    (H.exists_step (joinSpan u v).property).choose_spec

theorem dropAt_read (H : ClockPast d J h β) (hd : 0 < d) (u v w : Span)
    (he : joinSpan u v = w) (R : ℕ) (z : ((H.advance u).advance v).Atom R) :
    (dropAt H hd u v w he).read R z = (z.1.1, clockMerged _ (z.1.2,z.2)) := by
  subst w
  rfl

theorem merge_assoc {A : Type} {s : Finset ℝ} (z y w : ClockAtom A s) :
    clockMerged s (z,clockMerged s (y,w)) = clockMerged s (clockMerged s (z,y),w) := by
  simp only [clockMerged,clockConcat_assoc]

def Keeps.cut (hd : 0 < d) (J h β : ℝ) {l : List Span} {a b : Span}
    (hl : valid l) (ha : (top l).val < a.val) (hb : a.val < b.val) :
    Keeps d J h β (b::a::l) (b::l) := by
  refine ⟨dropAt (past d J h β l) hd _ _ _ (gap_sum ha.le hb.le),rfl,fun t ht R z => ?_⟩
  let E := dropAt (past d J h β l) hd _ _ _ (gap_sum ha.le hb.le)
  have e := dropAt_read (past d J h β l) hd _ _ _ (gap_sum ha.le hb.le) R z
  have e1 : (E.read R z).1 = z.1.1 := by rw [show E.read R z = _ from e]
  have e2 : (E.read R z).2 = clockMerged _ (z.1.2,z.2) := by rw [show E.read R z = _ from e]
  rcases (show t = b ∨ seen t l from ht) with rfl|ht
  · rw [top_shot,top_shot]
    erw [top_shot d J h β a l R z.1]
    erw [e1,e2]
    exact merge_assoc _ _ _
  rw [earlier_shot d J h β ⟨hl,ha.trans hb⟩ ht,
    earlier_shot d J h β (l := a::l) ⟨⟨hl,ha⟩,hb⟩ (Or.inr ht),
    earlier_shot d J h β ⟨hl,ha⟩ ht]
  erw [e1]

end ClockGrid
end
end IsingStability.Stopped

