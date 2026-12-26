import IncrementFresh

/-! # Exact pushforward on arbitrary events, including empty intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


open scoped Classical in
theorem zero_weight {A Y : Type} [Fintype A] (s : Finset ℝ) (g : ClockRecord A s → Y)
    (v : Y) : pushMass g (clockRecordWeight s 0) v =
    if g (clockEmpty s) = v then 1 else 0 := by
  have h (a : ClockRecord A s) (ha : a ≠ clockEmpty s) : clockRecordWeight s 0 a = 0 := by
    have hn : a.1 ≠ 0 := by
      rcases a with ⟨n,u,m⟩
      change n ≠ 0
      rintro rfl
      exact ha (by rw [show u = Fin.elim0 from Subsingleton.elim _ _,
        show m = Fin.elim0 from Subsingleton.elim _ _]; rfl)
    simp [clockRecordWeight,orderedClockMass,zero_pow hn]
  rw [pushMass]
  split
  next he =>
    rw [tsum_eq_single ⟨clockEmpty s,he⟩ (fun z hz => h _ (fun e => hz (Subtype.ext e)))]
    simp [clockRecordWeight,orderedClockMass,clockEmpty,cellProduct]
    exact Fin.prod_univ_zero _
  next he =>
    have hw (z : {w // g w = v}) : clockRecordWeight s 0 z.val = 0 :=
      h _ fun e => he ((congrArg g e.symm).trans z.property)
    simp only [hw,tsum_zero]

namespace Schedule
variable (S : Schedule d J h β) {I X Y : Type} [Fintype I]

theorem segment_map (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a ≤ b)
    (g : Record d J h β R → Y) (v : Y) :
    MeasurableSet {t | g (S.rings R a b t) = v} ∧
    seedLaw {t | g (S.rings R a b t) = v} =
      ENNReal.ofReal (pushMass g (clockRecordWeight _ (b.val-a.val)) v) := by
  rcases hab.eq_or_lt with rfl|h
  · classical
    rw [sub_self,zero_weight]
    split <;> rename_i he <;> simp [rings_refl,he]
  exact S.segment_law hd R h g v

theorem segment_atom (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a ≤ b)
    (w : Record d J h β R) :
    MeasurableSet {t | S.rings R a b t = w} ∧
    seedLaw {t | S.rings R a b t = w} =
      ENNReal.ofReal (clockRecordWeight _ (b.val-a.val) w) := by
  simpa only [id_eq,pushMass_id] using S.segment_map hd R hab id w

theorem segment_event (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a ≤ b)
    (E : Record d J h β R → Prop) :
    MeasurableSet {t | E (S.rings R a b t)} ∧
    seedLaw {t | E (S.rings R a b t)} =
      ENNReal.ofReal (pushMass E (clockRecordWeight _ (b.val-a.val)) True) := by
  simpa only [eq_iff_iff,iff_true] using S.segment_map hd R hab E True

theorem fresh_event (hd : 0 < d) (R : ℕ) (x : I → Span) {a b : Span} (hab : a < b)
    (hx : ∀ i, x i ≤ a) (F : (I → Shot d J h β R) → Prop) (E : Record d J h β R → Prop) :
    seedLaw {t | F (fun i => S.cube R t (x i)) ∧ E (S.rings R a b t)} =
      seedLaw {t | F (fun i => S.cube R t (x i))} * seedLaw {t | E (S.rings R a b t)} := by
  rw [(S.segment_event hd R hab.le E).2]
  simpa only [eq_iff_iff,iff_true] using (S.fresh hd R x hab hx F E True True).2

end Schedule

end ClockGrid
end
end IsingStability.Stopped
