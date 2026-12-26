import EventProject
import IncrementWord

/-! # A path of continuously marked words on all real cuts and cubes -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}


open ClockPast
variable {J h β : ℝ}
abbrev RealShot (d R : ℕ) (J h β : ℝ) :=
  TrueWord d R (clockBins d J h β) × (Bool → Spin (ClockCube d R))

namespace Schedule

variable (S : Schedule d J h β) (F : RingKey d → ↥(clockBins d J h β) → UniformMark.Mark)

def rawCube (R : ℕ) (t : Seed) (x : Span) : RealShot d R J h β :=
  (realWord F 0 (S.cube R t x).1, (S.cube R t x).2)

def rawRings (R : ℕ) (a b : Span) (t : Seed) : TrueWord d R (clockBins d J h β) :=
  realWord F (clockProfile (S.cube R t a).1.2.1) (S.rings R a b t)

theorem rawCube_read (R : ℕ) (t : Seed) (x : Span) :
    let w := (S.cube R t x).1
    (S.rawCube F R t x).1 =
      List.ofFn (fun i => (w.2.1 i,ringKey w.2.1 i,w.2.2 i,readMarks F w.2.1 w.2.2 i)) :=
  realWord_zero F _ _

theorem rawCube_clip (hr : R ≤ U) (t : Seed) (x : Span) :
    S.rawCube F R t x =
      (retainWord hr (S.rawCube F U t x).1, fun b => (S.rawCube F U t x).2 b ∘ clockInclude d hr) := by
  unfold rawCube
  rw [S.cube_restrict hr t x]
  dsimp only
  rw [realWord_clip]
  rfl

theorem rawRings_refl (R : ℕ) (a : Span) (t : Seed) : S.rawRings F R a a t = [] := by
  rw [rawRings,S.rings_refl,realWord_empty]

theorem rawRings_prefix (R : ℕ) {a b : Span} (hab : a ≤ b) (t : Seed) :
    (S.rawCube F R t a).1 ++ S.rawRings F R a b t = (S.rawCube F R t b).1 := by
  change realWord F 0 (S.cube R t a).1 ++ _ = realWord F 0 (S.cube R t b).1
  rw [← S.rings_prefix R hab t,realWord_concat,zero_add]
  rfl

theorem rawRings_glue (R : ℕ) {a b c : Span} (hab : a ≤ b) (hbc : b ≤ c) (t : Seed) :
    S.rawRings F R a b t ++ S.rawRings F R b c t = S.rawRings F R a c t := by
  apply List.append_cancel_left (as := (S.rawCube F R t a).1)
  rw [← List.append_assoc,S.rawRings_prefix F R hab,S.rawRings_prefix F R hbc,
    S.rawRings_prefix F R (hab.trans hbc)]

theorem rawRings_clip (hr : R ≤ U) {a b : Span} (hab : a ≤ b) (t : Seed) :
    retainWord hr (S.rawRings F U a b t) = S.rawRings F R a b t := by
  unfold rawRings
  rw [realWord_clip,S.rings_clip hr hab t,S.cube_restrict hr t a]
  have he : clockProfile (S.cube U t a).1.2.1 ∘ clockInclude d hr =
      clockProfile (clipAtom _ (clockInclude d hr) (S.cube U t a)).1.2.1 := by
    funext i
    exact (clockProfile_clip _ _ i).symm
  rw [he]

theorem rawCube_right (R : ℕ) (t : Seed) (x : Span) :
    ∃ r, x.val < r ∧ ∀ y : Span, x.val ≤ y.val → y.val < r →
      S.rawCube F R t y = S.rawCube F R t x := by
  obtain ⟨r,hr,he⟩ := S.cube_right R t x
  exact ⟨r,hr,fun y hy hy' => by rw [rawCube,rawCube,he y hy hy']⟩

theorem rawCube_left (R : ℕ) (t : Seed) (x : Span) (hx : 0 < x.val) :
    ∃ (a : RealShot d R J h β) (l : ℝ), 0 ≤ l ∧ l < x.val ∧
      ∀ y : Span, l < y.val → y.val < x.val → S.rawCube F R t y = a := by
  obtain ⟨a,l,hl,hh,he⟩ := S.cube_left R t x hx
  exact ⟨(realWord F 0 a.1,a.2),l,hl,hh,fun y hy hy' => by rw [rawCube,he y hy hy']⟩

theorem rawCube_variation (R : ℕ) (t : Seed) (T : Span) (u : ℕ → Span)
    (hu : ∀ i, i < n → (u i).val ≤ (u (i+1)).val)
    (hm : ∀ i, i < n → S.rawCube F R t (u i) ≠ S.rawCube F R t (u (i+1)))
    (hb : (u n).val ≤ T.val) : n ≤ (S.cube (wide d R) t T).1.1 := by
  apply S.cube_variation R t T u hu _ hb
  intro i hi he
  exact hm i hi (by rw [rawCube,rawCube,he])

end Schedule

end ClockGrid
end
end IsingStability.Stopped

