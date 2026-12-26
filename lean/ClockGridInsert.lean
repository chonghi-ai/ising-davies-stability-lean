import ClockGridCut

/-! # Inserting an arbitrary earlier time while keeping all previous observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

theorem insert_before (hd : 0 < d) (J h β : ℝ) (q : Span) (l : List Span)
    (hl : valid l) (hq : q.val ≤ (top l).val) :
    ∃ k, valid k ∧ seen q k ∧ (∀ t, seen t l → seen t k) ∧ Nonempty (Keeps d J h β k l) := by
  induction l with
  | nil =>
    have he : q = origin := Subtype.ext (le_antisymm hq q.property)
    exact ⟨[],trivial,he,fun _ h => h, ⟨Keeps.identity _ _ _ _ _⟩⟩
  | cons a l ih =>
    rcases lt_or_ge (top l).val q.val with hlt|hle
    · rcases (show q.val ≤ a.val from hq).eq_or_lt with he|hg
      · exact ⟨a::l,hl,Or.inl (Subtype.ext he),fun _ h => h,⟨Keeps.identity _ _ _ _ _⟩⟩
      refine ⟨a::q::l,⟨⟨hl.1,hlt⟩,hg⟩,Or.inr (Or.inl rfl),?_,⟨Keeps.cut hd J h β hl.1 hlt hg⟩⟩
      exact fun t ht => (show t = a ∨ seen t l from ht).imp_right Or.inr
    obtain ⟨k,hk,hqk,hmem,⟨F⟩⟩ := ih hl.1 hle
    refine ⟨a::k,⟨hk,by rw [F.eq]; exact hl.2⟩,Or.inr hqk,?_,⟨F.advance hd a⟩⟩
    exact fun t ht => (show t = a ∨ seen t l from ht).imp_right (hmem t)


structure Refines (d : ℕ) (J h β : ℝ) (k l : List Span) where
  read : ∀ R, (past d J h β k).Atom R → (past d J h β l).Atom R
  push : ∀ R, pushMass (read R) ((past d J h β k).mass R) = (past d J h β l).mass R
  old : ∀ t, seen t l → seen t k
  keep : ∀ t, seen t l → ∀ R z, shot d J h β l R (read R z) t = shot d J h β k R z t

theorem insert_time (hd : 0 < d) (J h β : ℝ) (q : Span) (l : List Span) (hl : valid l) :
    ∃ k, valid k ∧ seen q k ∧ Nonempty (Refines d J h β k l) := by
  rcases lt_or_ge (top l).val q.val with hg|hg
  · refine ⟨q::l,⟨hl,hg⟩,Or.inl rfl,⟨fun R z => z.1,fun R =>
      (past d J h β l).advance_fst (gap (top l) q) R,fun _ ht => Or.inr ht,
      fun t ht R z => (earlier_shot d J h β ⟨hl,hg⟩ ht R z).symm⟩⟩
  obtain ⟨k,hk,hq,hmem,⟨F⟩⟩ := insert_before hd J h β q l hl hg
  exact ⟨k,hk,hq,⟨F.fac.read,F.fac.push,hmem,F.shot_eq⟩⟩

end ClockGrid
end
end IsingStability.Stopped

