import ClockMeasureMixed

/-! # Complete a finite past by adding its right endpoint -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


theorem truncate {l : List Span} (hl : valid l) (a : Span) :
    ∃ k : List Span, valid k ∧ top k = a ∧ ∀ t, seen t l → t ≤ a → seen t k := by
  induction l with
  | nil =>
    rcases a.property.eq_or_lt with h|h
    · exact ⟨[],trivial,Subtype.ext h,fun _ ht _ => ht⟩
    exact ⟨[a],⟨trivial,h⟩,rfl,fun _ ht _ => Or.inr ht⟩
  | cons b l ih =>
    rcases lt_trichotomy b.val a.val with h|h|h
    · exact ⟨a::b::l,⟨hl,h⟩,rfl,fun _ ht _ => Or.inr ht⟩
    · exact ⟨b::l,hl,Subtype.ext h,fun _ ht _ => ht⟩
    obtain ⟨k,hk,he,hc⟩ := ih hl.1
    refine ⟨k,hk,he,fun t ht hta => ?_⟩
    rcases (show t = b ∨ seen t l from ht) with rfl|ht
    · exact (not_le.mpr h hta).elim
    exact hc _ ht hta

theorem past_cuts {I : Type} [Fintype I] (x : I → Span) {a : Span} (h : ∀ i, x i ≤ a) :
    ∃ l : List Span, valid l ∧ top l = a ∧ ∀ i, seen (x i) l := by
  obtain ⟨l,hl,hx⟩ := real_cuts x Finset.univ
  obtain ⟨k,hk,he,hc⟩ := truncate hl a
  exact ⟨k,hk,he,fun i => hc _ (hx i (Finset.mem_univ _)) (h i)⟩

theorem step_record (H : ClockPast d J h β) (u : Span) (R : ℕ)
    {X Y : Type} (f : H.Atom R → X)
    (g : ClockRecord (ClockCube d R) (clockBins d J h β) → Y) :
    pushMass (fun z : H.Next R => (f z.1,g z.2.1)) ((H.advance u).mass R) =
      fun p => pushMass f (H.mass R) p.1 *
        pushMass g (clockRecordWeight _ u.val) p.2 := by
  have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
  have step := (H.exists_step u.property).choose_spec.1 R
  change pushMass (Prod.map f g ∘ clockPastRecord _) ((H.advance u).mass R) = _
  erw [← pushMass_trans _ _ _ ((H.advance u).total R).summable]
  have he : pushMass (clockPastRecord (B := ClockCube d R) (X:=H.Atom R) (clockBins d J h β)) ((H.advance u).mass R) =
      fun z => H.mass R z.1 * clockRecordWeight _ u.val z.2 := step.2.2.1
  erw [he]
  exact pushMass_prod f g (H.total R).summable
    (clockRecordWeight_one _ _ (clockBins_bounds d J h β) (heatThresholds_one _) u.property).summable
    (H.nonneg R) (clockRecordWeight_nonneg _ (clockBins_bounds d J h β) u.property)

end ClockGrid
end
end IsingStability.Stopped
