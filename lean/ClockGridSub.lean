import ClockGridThin

/-! # Arbitrary subgrids of a sampled grid have the original history law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

def Refines.comp {l k r : List Span} (F : Refines d J h β l k) (G : Refines d J h β k r) :
    Refines d J h β l r where
  read R := G.read R ∘ F.read R
  push R := by
    rw [← pushMass_trans _ _ _ ((past _ _ _ _ _).total _).summable,F.push,G.push]
  old t ht := F.old _ (G.old t ht)
  keep t ht R z := (G.keep t ht R _).trans (F.keep t (G.old t ht) R z)

def Refines.trim (d : ℕ) (J h β : ℝ) {a : Span} {k : List Span} (hk : valid (a::k)) :
    Refines d J h β (a::k) k where
  read _ z := z.1
  push R := (past d J h β k).advance_fst (gap (top k) a) R
  old _ ht := Or.inr ht
  keep _ ht R z := (earlier_shot d J h β hk ht R z).symm

theorem thin (hd : 0 < d) (J h β : ℝ) {l k : List Span} (hl : valid l) (hk : valid k)
    (hm : Contains l k) : Nonempty (Refines d J h β k l) := by
  induction k with
  | nil =>
    cases l with
    | nil => exact ⟨⟨fun _ => id,fun _ => pushMass_id _,hm,fun _ _ _ _ => rfl⟩⟩
    | cons b l =>
      have he : b = origin := hm b (Or.inl rfl)
      have hlt : (top l).val < b.val := hl.2
      rw [he] at hlt
      exact (hlt.not_ge (top l).property).elim
  | cons a k ih =>
    by_cases he : top l = a
    · cases l with
      | nil =>
        have hlt : (top k).val < a.val := hk.2
        rw [← he] at hlt
        exact (hlt.not_ge (top k).property).elim
      | cons b l =>
        have he' : b = a := he
        subst a
        have h' : Contains l k := fun t ht => below_cut (hm t (Or.inr ht)) (past_lt hl ht)
        let F := (fixed_end hd J h β hl hk h').some
        exact ⟨⟨F.fac.read,F.fac.push,hm,F.shot_eq⟩⟩
    have hlt : (top l).val < a.val := lt_of_le_of_ne
      (seen_le hk (hm _ (seen_top l))) (fun heq => he (Subtype.ext heq))
    have h' : Contains l k := fun t ht =>
      below_cut (hm t ht) ((seen_le hl ht).trans_lt hlt)
    exact ⟨(Refines.trim d J h β hk).comp (ih hk.1 h').some⟩

end ClockGrid
end
end IsingStability.Stopped

