import EventSample

/-! # Global disjointness of the auxiliary coordinates for separate real intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}


open ClockPast UniformMark MeasureTheory
variable {J h β : ℝ}

theorem prevRings_bound {A : Type} [DecidableEq A] (u : Fin n → A) (i : Fin n) :
    prevRings u i < clockProfile u (u i) := by
  rw [prevRings,clockProfile_sum_rings]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · by_cases e : u j = u i
    · by_cases h : j < i <;> simp [h,e]
    simp [e]
  · simp

theorem shiftedKey_injective (z : SiteOffsets d R) (u : Fin n → ClockCube d R) :
    Function.Injective (shiftedKey z u) := by
  intro i j he
  have h : u i = u j := latticeSite_injective (congrArg Prod.fst he)
  have he' : z (u i) + prevRings u i = z (u j) + prevRings u j := congrArg Prod.snd he
  rw [h] at he'
  exact (ringKey u).injective (Prod.ext (congrArg latticeSite h) (Nat.add_left_cancel he'))

namespace Schedule

variable (S : Schedule d J h β)

def offset (R : ℕ) (t : Seed) (a : Span) : SiteOffsets d R := clockProfile (S.cube R t a).1.2.1

theorem offset_clip (hr : R ≤ U) (t : Seed) (a : Span) (x : ClockCube d R) :
    S.offset R t a x = S.offset U t a (clockInclude d hr x) := by
  unfold offset
  rw [S.cube_restrict hr t a]
  exact clockProfile_clip _ _ _

theorem offset_add (R : ℕ) (t : Seed) {a b : Span} (hab : a ≤ b) :
    S.offset R t a + clockProfile (S.rings R a b t).2.1 = S.offset R t b := by
  unfold offset
  rw [← clockProfile_concat,S.rings_prefix R hab t]

theorem offset_le (t : Seed) {a b : Span} (hab : a ≤ b) (x : ClockCube d R)
    (y : ClockCube d U) (he : latticeSite x = latticeSite y) :
    S.offset R t a x ≤ S.offset U t b y := by
  have hi : clockInclude d (le_max_left R U) x = clockInclude d (le_max_right R U) y := by
    apply latticeSite_injective
    rwa [latticeSite_include,latticeSite_include]
  rw [S.offset_clip (le_max_left R U),S.offset_clip (le_max_right R U),hi,
    ← S.offset_add (max R U) t hab,Pi.add_apply]
  exact Nat.le_add_right _ _

theorem before_key (t : Seed) {a b c : Span} (hab : a ≤ b) (hbc : b ≤ c)
    (w : Record d J h β R) (hw : S.rings R a b t = w)
    (i : Fin w.1) (v : Record d J h β U) (j : Fin v.1) :
    shiftedKey (S.offset R t a) w.2.1 i ≠ shiftedKey (S.offset U t c) v.2.1 j := by
  intro he
  have hs : latticeSite (w.2.1 i) = latticeSite (v.2.1 j) := congrArg Prod.fst he
  have hm := S.offset_le t hbc _ _ hs
  have hn := S.offset_add R t hab
  rw [hw] at hn
  rw [← hn, Pi.add_apply] at hm
  have hp := prevRings_bound w.2.1 i
  have he' : S.offset R t a (w.2.1 i) + prevRings w.2.1 i =
      S.offset U t c (v.2.1 j) + prevRings v.2.1 j := congrArg Prod.snd he
  omega

variable {I : Type} [Fintype I] {a b : I → Span} {r : I → ℕ}

theorem interval_keys (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (w : ∀ i, Record d J h β (r i)) (t : Seed)
    (hw : ∀ i, S.rings (r i) (a i) (b i) t = w i) :
    Function.Injective (fun p : Σ i, Fin (w i).1 =>
      shiftedKey (S.offset (r p.1) t (a p.1)) (w p.1).2.1 p.2) := by
  have hpos (i) (j : Fin (w i).1) : a i < b i := by
    refine lt_of_le_of_ne (hab i) fun h => ?_
    have hh := hw i
    rw [h,S.rings_refl] at hh
    exact Nat.not_lt_zero _ (j.isLt.trans_eq (congrArg Sigma.fst hh.symm))
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  by_cases hik : i = k
  · subst k
    exact congrArg (Sigma.mk i) (shiftedKey_injective _ _ he)
  rcases le_total (a i) (a k) with h|h
  · have hb := last_before hs (Finset.mem_univ i) (Finset.mem_univ k) hik h (hpos k l)
    exact (S.before_key t (hab i) hb _ (hw i) j (w k) l he).elim
  · have hb := last_before hs (Finset.mem_univ k) (Finset.mem_univ i) (Ne.symm hik) h (hpos i j)
    exact (S.before_key t (hab k) hb _ (hw k) l (w i) j he.symm).elim

end Schedule

end ClockGrid
end
end IsingStability.Stopped

