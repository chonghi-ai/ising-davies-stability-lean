import ClockMeasureFinite

/-! # Complete cube paths including the nominally free boundary -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


namespace Schedule

def wide (d R : ℕ) := R+d*(R+1)

theorem le_wide (d R : ℕ) : R ≤ wide d R := Nat.le_add_right _ _

theorem wide_active (d R : ℕ) (i : ClockCube d R) :
    torusDepth (clockCentre d (wide d R)) (clockInclude d (le_wide d R) i) < wide d R + 1 :=
  Nat.lt_succ_of_le ((clockInclude_depth_bound (le_wide d R) i).trans (Nat.le_add_left _ _))

def whole {R : ℕ} (z : Local d J h β (wide d R)) : Shot d J h β R :=
  ⟨clockClip _ (clockInclude d (le_wide d R)) z.1,
    fun v i => z.2 v ⟨clockInclude d (le_wide d R) i,wide_active _ _ _⟩⟩

theorem whole_active {R : ℕ} (z : Shot d J h β (wide d R)) :
    whole (R := R) (activeShot z) = clipAtom _ (clockInclude d (le_wide d R)) z := rfl

variable (S : Schedule d J h β)

def cube (R : ℕ) (t : Seed) (x : Span) : Shot d J h β R :=
  whole (R := R) (S.path (wide d R) t x)

theorem cube_active (R : ℕ) (t : Seed) (x : Span) :
    activeShot (S.cube R t x) = S.path R t x := (S.path_restrict (le_wide d R) t x).symm

theorem cube_right (R : ℕ) (t : Seed) (x : Span) :
    ∃ r, x.val < r ∧ ∀ y : Span, x.val ≤ y.val → y.val < r → S.cube R t y = S.cube R t x := by
  obtain ⟨r,h1,h2⟩ := S.path_right (wide d R) t x
  exact ⟨r,h1,fun y h hy => congrArg (whole (R := R)) (h2 y h hy)⟩

theorem cube_left (R : ℕ) (t : Seed) (x : Span) (hx : 0 < x.val) :
    ∃ (a : Shot d J h β R) (l : ℝ), 0 ≤ l ∧ l < x.val ∧
      ∀ y : Span, l < y.val → y.val < x.val → S.cube R t y = a := by
  obtain ⟨a,l,h1,h2,h3⟩ := S.path_left (wide d R) t x hx
  exact ⟨_,l,h1,h2,fun y h hy => congrArg (whole (R := R)) (h3 y h hy)⟩

theorem cube_germ (R : ℕ) (t : Seed) (x : Span) :
    ∃ r, x.val < r ∧ ∀ q, x.val < stamp q → stamp q < r → S.sample R q t = S.cube R t x := by
  obtain ⟨r,h1,h2⟩ := S.path_germ (wide d R) t x
  refine ⟨r,h1,fun q h hu => ?_⟩
  rw [S.restrict (le_wide d R)]
  exact congrArg (whole (R := R)) (h2 q h hu)

theorem cube_restrict {R U : ℕ} (hr : R ≤ U) (t : Seed) (x : Span) :
    S.cube R t x = clipAtom _ (clockInclude d hr) (S.cube U t x) := by
  obtain ⟨r,h1,h2⟩ := S.cube_germ R t x
  obtain ⟨s,h3,h4⟩ := S.cube_germ U t x
  obtain ⟨q,hq,hq'⟩ := between_times x.property (lt_min h1 h3)
  rw [← h2 q hq (lt_min_iff.mp hq').1,← h4 q hq (lt_min_iff.mp hq').2]
  exact S.restrict hr q t

theorem cube_ae (hd : 0 < d) :
    ∀ᵐ t ∂seedLaw, ∀ R q, S.cube R t (asSpan q) = S.sample R q t := by
  filter_upwards [seed_ae hd S] with t ht
  intro R q
  rw [cube,ht,S.restrict (le_wide d R) q t]
  rfl

end Schedule

end ClockGrid
end
end IsingStability.Stopped
