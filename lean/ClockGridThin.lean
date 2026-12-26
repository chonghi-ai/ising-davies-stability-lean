import ClockGridDraw

/-! # Forgetting arbitrary intermediate observations with fixed terminal time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

abbrev Contains (l k : List Span) := ∀ t, seen t l → seen t k

theorem past_lt {a t : Span} {l : List Span} (hl : valid (a::l)) (ht : seen t l) :
    t.val < a.val := (seen_le hl.1 ht).trans_lt hl.2

theorem below_cut {a t : Span} {l : List Span} (ht : seen t (a::l)) (hne : t.val < a.val) :
    seen t l :=
  (show t = a ∨ seen t l from ht).resolve_left (fun h => hne.ne (congrArg Subtype.val h))

theorem contains_cons (a : Span) {l k : List Span} (h : Contains l k) : Contains (a::l) (a::k) :=
  fun t ht => (show t = a ∨ seen t l from ht).imp_right (h t)

def Keeps.comp {l k r : List Span} (F : Keeps d J h β l k) (G : Keeps d J h β k r)
    (hr : Contains r k) : Keeps d J h β l r where
  fac := F.fac.comp G.fac
  eq := F.eq.trans G.eq
  shot_eq t ht R z := (G.shot_eq t ht R _).trans (F.shot_eq t (hr t ht) R z)

theorem fixed_end (hd : 0 < d) (J h β : ℝ) {a : Span} {l k : List Span}
    (hl : valid (a::l)) (hk : valid (a::k)) (hm : Contains l k) :
    Nonempty (Keeps d J h β (a::k) (a::l)) := by
  induction k generalizing a l with
  | nil =>
    cases l with
    | nil => exact ⟨Keeps.identity _ _ _ _ _⟩
    | cons b l =>
      have he : b = origin := hm b (Or.inl rfl)
      have hlt : (top l).val < b.val := hl.1.2
      rw [he] at hlt
      exact (hlt.not_ge (top l).property).elim
  | cons c k ih =>
    by_cases he : top l = c
    · cases l with
      | nil =>
        have hlt : (top k).val < c.val := hk.1.2
        rw [← he] at hlt
        exact (hlt.not_ge (top k).property).elim
      | cons b l =>
        have he' : b = c := he
        subst c
        have h' : Contains l k := fun t ht => below_cut (hm t (Or.inr ht)) (past_lt hl.1 ht)
        exact ⟨(ih hl.1 hk.1 h').some.advance hd a⟩
    have hlt : (top l).val < c.val := lt_of_le_of_ne
      (seen_le hk.1 (hm _ (seen_top l))) (fun h => he (Subtype.ext h))
    have h' : Contains l k := fun t ht =>
      below_cut (hm t ht) ((seen_le hl.1 ht).trans_lt hlt)
    have hca : c.val < a.val := hk.2
    have hk' : valid (a::k) := ⟨hk.1.1,hk.1.2.trans hca⟩
    exact ⟨(Keeps.cut hd J h β hk.1.1 hk.1.2 hca).comp (ih hl hk' h').some
      (contains_cons _ h')⟩

end ClockGrid
end
end IsingStability.Stopped

