import ClockSuffixTV

/-! # One fresh increment after an arbitrary recorded past -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


def clockPastRecord {B X : Type} (s : Finset ℝ) (z : X × ClockAtom B s) :
    X × ClockRecord B s := (z.1,z.2.1)

def ClockSuffixLaw {B X : Type} [Fintype B] [DecidableEq B] (s : Finset ℝ)
    (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ) (last : X → Bool → Spin B)
    (u : ℝ) (Q : X → ℝ) (P : X × ClockAtom B s → ℝ) : Prop :=
  (0 ≤ P) ∧ HasSum P 1 ∧
  pushMass (clockPastRecord s) P = (fun z => Q z.1 * clockRecordWeight s u z.2) ∧
  (∀ z, 0 < P z → clockContinue s p depth k (last z.1) z.2.1 z.2.2)

variable {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {s : Finset ℝ} {p : B → Spin B → ℝ} {depth : B → ℕ} {k : ℕ}
    {last : X → Bool → Spin B} {u : ℝ} {Q : X → ℝ} {P W : X × ClockAtom B s → ℝ}

theorem ClockSuffixLaw.first (h : ClockSuffixLaw s p depth k last u Q P)
    (hw : HasSum (clockRecordWeight (A := B) s u) 1) :
    pushMass Prod.fst P = Q := by
  change pushMass (Prod.fst ∘ clockPastRecord s) P = _
  rw [← pushMass_trans _ _ _ h.2.1.summable,h.2.2.1]
  exact pushMass_first _ hw

theorem ClockSuffixLaw.record (h : ClockSuffixLaw s p depth k last u Q P)
    (hm : HasSum Q 1) :
    pushMass Prod.snd (pushMass (clockPastRecord s) P) = clockRecordWeight s u := by
  rw [h.2.2.1]
  funext a
  let e : X ≃ {z : X × ClockRecord B s // z.2 = a} :=
    { toFun := fun x => ⟨(x,a),rfl⟩
      invFun := fun v => v.val.1
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Prod.ext rfl v.property.symm) }
  rw [pushMass,← e.tsum_eq]
  exact (hm.mul_right (clockRecordWeight s u a)).tsum_eq.trans (one_mul _)

def suffixBad {A B : Type} [DecidableEq B] (s : Finset ℝ) (e : A ↪ B)
    (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ) (a : ClockRecord B s) : Prop :=
  ∃ i, suffixInfluence s p depth k (e i) (clockEncode s a.2)

omit [DecidableEq A] [Fintype A] in
theorem ClockSuffixLaw.tv (h : ClockSuffixLaw s p depth k last u Q P)
    (w : ClockSuffixLaw s p depth k last u Q W) (hm : HasSum Q 1)
    (f : X → Y) (e : A ↪ B) :
    massVariation (pushMass (Prod.map f (clipAtom s e)) P)
    (pushMass (Prod.map f (clipAtom s e)) W) ≤
      ∑' a, clockRecordWeight s u a * eventFlag (suffixBad s e p depth k a) := by
  let run (z : X × ClockRecord B s) : Y × ClockAtom A s :=
    (f z.1,⟨clockClip s e z.2,fun b => heatRun p s (clockEncode s z.2.2) (last z.1 b) ∘ e⟩)
  have hz := massTest_push Prod.snd (pushMass_one (clockPastRecord s) h.2.1)
    (pushMass_nonneg _ h.1) (fun a => eventFlag (suffixBad s e p depth k a))
    (fun _ => by unfold eventFlag; split <;> simp)
  rw [h.record hm] at hz
  rw [← hz.tsum_eq]
  refine massVariation_ambiguity (clockPastRecord s) _ run (suffixBad s e p depth k ∘ Prod.snd)
    h.2.1 w.2.1 h.1 w.1 (h.2.2.1.trans w.2.2.1.symm) ?_
  intro z he hb
  obtain ⟨R,hR,h'⟩ := he.elim (h.2.2.2 z) (w.2.2.2 z)
  have ht : (fun b => z.2.2 b ∘ e) =
      (fun b => heatRun p s (clockEncode s z.2.1.2) (last z.1 b) ∘ e) := by
    funext b i
    exact of_not_not fun hn => hb ⟨i,last z.1,R,hR,z.2.2,h',b,hn⟩
  exact Prod.ext rfl (congrArg (fun V => (⟨clockClip s e z.2.1,V⟩ : ClockAtom A s)) ht)

end
end IsingStability.Stopped

