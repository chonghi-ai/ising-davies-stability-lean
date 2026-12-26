import ClockSuffixMap

/-! # Removing the interface between two successive increments -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {s : Finset ℝ} {p : B → Spin B → ℝ} {depth : B → ℕ} {k : ℕ}
    {last : X → Bool → Spin B} {u : ℝ} {Q : X → ℝ} {P W : X × ClockAtom B s → ℝ}

variable {v : ℝ}

omit [Fintype B] in
theorem clockContinue_concat (H : Bool → Spin B) (a b : ClockRecord B s)
    (T U : Bool → Spin B) (ha : clockContinue s p depth k H a T)
    (hb : clockContinue s p depth k T b U) :
    clockContinue s p depth k H (clockConcat s a b) U := by
  revert U
  refine clockRecord_induction s (fun r => ∀ U, clockContinue s p depth k T r U →
    clockContinue s p depth k H (clockConcat s a r) U) ?_ ?_ b
  · rintro U ⟨W,hW,h⟩
    rw [clockConcat_empty]
    exact clockContinue_free s p depth k H a T U ha ((show U = W from h).symm ▸ hW)
  intro r ih i m U hr
  obtain ⟨X,hX,he⟩ := (clockContinue_append s p depth k T r i m U).mp hr
  rw [clockConcat_append,clockContinue_append]
  exact ⟨X,ih X hX,he⟩

def clockCutPast {B X : Type} (s : Finset ℝ)
    (z : (X × ClockRecord B s) × ClockRecord B s) : X × ClockRecord B s :=
  (z.1.1, clockConcat s z.1.2 z.2)

omit [DecidableEq B] in
theorem clockCutPast_convolution (s : Finset ℝ) (Q : X → ℝ) (u v : ℝ) :
    pushMass (clockCutPast (B := B) s)
      (fun z => Q z.1.1 * clockRecordWeight s u z.1.2 * clockRecordWeight s v z.2) =
    fun w => Q w.1 * clockRecordWeight s (u+v) w.2 := by
  funext w
  rcases w with ⟨x,a⟩
  let e : {z : ClockRecord B s × ClockRecord B s // clockConcat s z.1 z.2 = a} ≃
      {z : (X × ClockRecord B s) × ClockRecord B s // clockCutPast s z = (x,a)} :=
    { toFun := fun z => ⟨((x,z.val.1),z.val.2),Prod.ext rfl z.property⟩
      invFun := fun z => ⟨(z.val.1.2,z.val.2),congrArg Prod.snd z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext
        (Prod.ext (Prod.ext (congrArg Prod.fst z.property).symm rfl) rfl) }
  rw [pushMass,← e.tsum_eq,← (clockCutEquiv s a).tsum_eq,tsum_fintype]
  change _ = Q x * clockRecordWeight s (u+v) a
  rw [← clockCut_convolution,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

def clockDropCut {B X : Type} (s : Finset ℝ)
    (z : (X × ClockAtom B s) × ClockAtom B s) : X × ClockAtom B s :=
  (z.1.1, clockMerged s (z.1.2,z.2))

theorem ClockSuffixLaw.merge [Nonempty B] {Z : (X × ClockAtom B s) × ClockAtom B s → ℝ}
    (h : ClockSuffixLaw s p depth k last u Q P)
    (g : ClockSuffixLaw s p depth k (fun z : X × ClockAtom B s => z.2.2) v P Z)
    (hs : ∀ w ∈ s, w ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (hv : 0 ≤ v) :
    ClockSuffixLaw s p depth k last (u+v) Q (pushMass (clockDropCut s) Z) := by
  have hg := clockRecordWeight_one s B hs h1 hv
  refine ⟨pushMass_nonneg _ g.1,pushMass_one _ g.2.1,?_,?_⟩
  · rw [pushMass_trans _ _ _ g.2.1.summable]
    change pushMass (clockCutPast s ∘ (Prod.map (clockPastRecord s) id ∘ clockPastRecord s)) Z = _
    rw [← pushMass_trans _ _ _ g.2.1.summable,← pushMass_trans _ _ _ g.2.1.summable,
      g.2.2.1,pushMass_prod _ _ h.2.1.summable hg.summable h.1
        (fun _ => clockRecordWeight_nonneg s hs hv _),h.2.2.1,pushMass_id]
    exact clockCutPast_convolution s Q u v
  intro z hz
  obtain ⟨a,rfl,ha⟩ := pushMass_pos (clockDropCut s) Z z hz
  have hpos : 0 < P a.1 := by
    rw [← g.first hg]
    exact ha.trans_le (pushMass_lower Prod.fst g.2.1.summable g.1 a)
  exact clockContinue_concat _ _ _ _ _ (h.2.2.2 a.1 hpos) (g.2.2.2 a ha)

end
end IsingStability.Stopped

