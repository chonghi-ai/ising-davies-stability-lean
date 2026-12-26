import Heat26Defs

/-! # The selected cube and solved spin history are measurable -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

variable [MeasurableSpace Ω] (W : Prefixes Ω d J h β)
    (hw : ∀ (U : ℕ) (F : Record d J h β U → Prop), MeasurableSet {p : Span × Ω | F (W U p.2 p.1)})

open Classical in
theorem first_event {A : Type} [MeasurableSpace A] (B : A → ℕ → Prop)
    (hm : ∀ i, MeasurableSet {p | B p i}) (n : ℕ) :
    MeasurableSet {p | (if h : ∃ i, B p i then Nat.find h else 0) = n} := by
  classical
  have he : {p | (if h : ∃ i, B p i then Nat.find h else 0) = n} =
      ({p | B p n} ∩ (⋂ i : Fin n, {p | B p i.val}ᶜ)) ∪
      ((⋃ i, {p | B p i})ᶜ ∩ {_p | 0 = n}) := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
      Set.mem_iUnion]
    by_cases hs : ∃ i, B p i
    · rw [dite_eq_left hs,Nat.find_eq_iff]
      simp only [hs,not_true_eq_false,false_and,or_false]
      exact and_congr_right fun _ => ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩
    rw [dite_eq_right hs]
    simp only [hs,not_false_eq_true,true_and,show ¬B p n
      from fun e => hs ⟨n,e⟩,false_and,false_or]
  rw [he]
  have h0 : MeasurableSet {_p : A | 0 = n} := by
    by_cases hn : 0 = n <;> simp [hn]
  exact ((hm n).inter (MeasurableSet.iInter fun i : Fin n => (hm i.val).compl)).union
    ((MeasurableSet.iUnion hm).compl.inter h0)

include hw in
theorem layer_event (R n : ℕ) :
    MeasurableSet {p : Span × Ω | layer W R p.2 p.1 = n} :=
  first_event (fun p : Span × Ω => shield W R p.2 p.1)
    (fun i => hw _ (fun w => ¬outside (Nat.le_add_right R i) w)) n

include hw in
theorem solve_event (R : ℕ) (G : Shot d J h β R → Prop) :
    MeasurableSet {p : Span × Ω | G (solve W R p.2 p.1)} := by
  have he : {p : Span × Ω | G (solve W R p.2 p.1)} =
      ⋃ n, {p : Span × Ω | layer W R p.2 p.1 = n} ∩
        {p | G (predict (Nat.le_add_right R n) (W (R+n) p.2 p.1))} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (layer_event W hw R n).inter
    (hw _ (fun w => G (predict (Nat.le_add_right R n) w)))

end ClockGrid
end
end IsingStability.Stopped
