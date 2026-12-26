import ClockMeasureMixed

/-! # Reading the unique marked segment between two observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


abbrev Record (d : ℕ) (J h β : ℝ) (R : ℕ) :=
  ClockRecord (ClockCube d R) (clockBins d J h β)

open scoped Classical in
def suffix {A : Type} {s : Finset ℝ} (a b : ClockRecord A s) : ClockRecord A s :=
  if h : ∃ z, clockConcat s a z = b then h.choose else clockEmpty s

theorem suffix_concat {A : Type} {s : Finset ℝ} (a b : ClockRecord A s) :
    suffix a (clockConcat s a b) = b := by
  have h : ∃ z, clockConcat s a z = clockConcat s a b := ⟨b,rfl⟩
  rw [suffix,dite_eq_left h]
  exact congrArg Prod.snd (clockConcat_cancel s rfl h.choose_spec)

theorem suffix_diag {A : Type} {s : Finset ℝ} (a : ClockRecord A s) :
    suffix a a = clockEmpty s := by
  simpa only [clockConcat_empty] using suffix_concat a (clockEmpty s)

namespace Schedule
variable (S : Schedule d J h β) {I X Y : Type} [Fintype I]

def rings (R : ℕ) (a b : Span) (t : Seed) : Record d J h β R :=
  suffix (S.cube R t a).1 (S.cube R t b).1

theorem rings_refl (R : ℕ) (a : Span) (t : Seed) : S.rings R a a t = clockEmpty _ :=
  suffix_diag _

theorem rings_prefix (R : ℕ) {a b : Span} (hab : a ≤ b) (t : Seed) :
    clockConcat _ (S.cube R t a).1 (S.rings R a b t) = (S.cube R t b).1 := by
  obtain ⟨w,hw,_⟩ := S.cube_follows R t hab
  rw [rings,← hw,suffix_concat]

theorem rings_continue (R : ℕ) {a b : Span} (hab : a ≤ b) (t : Seed) :
    clockContinue (clockBins d J h β) (torusProb J h β) (torusDepth (clockCentre d R))
      (R+1) (S.cube R t a).2 (S.rings R a b t) (S.cube R t b).2 := by
  obtain ⟨w,hw,h⟩ := S.cube_follows R t hab
  rwa [rings,← hw,suffix_concat]

theorem rings_glue (R : ℕ) {a b c : Span} (hab : a ≤ b) (hbc : b ≤ c) (t : Seed) :
    clockConcat _ (S.rings R a b t) (S.rings R b c t) = S.rings R a c t := by
  have h := S.rings_prefix R hbc t
  rw [← S.rings_prefix R hab t,clockConcat_assoc] at h
  conv_rhs => rw [rings,← h,suffix_concat]

theorem rings_clip {U : ℕ} (hr : R ≤ U) {a b : Span} (hab : a ≤ b) (t : Seed) :
    clockClip _ (clockInclude d hr) (S.rings U a b t) = S.rings R a b t := by
  have h := congrArg (clockClip _ (clockInclude d hr)) (S.rings_prefix U hab t)
  rw [clockClip_concat] at h
  unfold rings
  rw [S.cube_restrict hr t a,S.cube_restrict hr t b]
  change _ = suffix (clockClip _ (clockInclude d hr) _) (clockClip _ (clockInclude d hr) _)
  rw [← h,suffix_concat]
  rfl

end Schedule

end ClockGrid
end
end IsingStability.Stopped
