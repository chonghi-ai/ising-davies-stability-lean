import EventKey
import UniformMarkRaw
import ClockConcatWord
import Mathlib.Data.List.OfFn

/-! # Real marks read using the occurrence number at the site -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}


variable {s : Finset ℝ}

def readMarks (F : RingKey d → ↥s → UniformMark.Mark)
    (u : Fin n → ClockCube d R) (m : Fin n → ↥s) : Fin n → UniformMark.Mark :=
  fun i => F (ringKey u i) (m i)

variable {A : Type} [DecidableEq A]

theorem clockProfile_sum_rings (u : Fin n → A) (x : A) :
    clockProfile u x = ∑ j, if u j = x then 1 else 0 := by
  simp [clockProfile, Fintype.card_subtype]

theorem clockProfile_snoc (u : Fin n → A) (v x : A) :
    clockProfile (Fin.snoc u v) x = clockProfile u x + if v = x then 1 else 0 := by
  rw [clockProfile_sum_rings,Fin.sum_univ_castSucc,clockProfile_sum_rings]
  simp

theorem prevRings_snoc (u : Fin n → A) (v : A) (j : Fin n) :
    prevRings (Fin.snoc u v) j.castSucc = prevRings u j := by
  rw [prevRings,Fin.sum_univ_castSucc,prevRings]
  have h : ¬ Fin.last n < j.castSucc := not_lt.mpr (Fin.le_last _)
  simp [h]

theorem prevRings_snoc_last (u : Fin n → A) (v : A) :
    prevRings (Fin.snoc u v) (Fin.last n) = clockProfile u v := by
  rw [prevRings,Fin.sum_univ_castSucc,clockProfile_sum_rings]
  simp

abbrev SiteOffsets (d R : ℕ) := ClockCube d R → ℕ

def shiftedKey (z : SiteOffsets d R) (u : Fin n → ClockCube d R) (i : Fin n) : RingKey d :=
  (latticeSite (u i), z (u i) + prevRings u i)

theorem shiftedKey_zero (u : Fin n → ClockCube d R) (i : Fin n) :
    shiftedKey 0 u i = ringKey u i := by
  simp [shiftedKey,ringKey]
  rfl

/-- Each entry retains local site, global event name, finite mark and continuous mark. -/
abbrev TrueWord (d R : ℕ) (s : Finset ℝ) :=
  List (ClockCube d R × RingKey d × ↥s × UniformMark.Mark)

variable (F : RingKey d → ↥s → UniformMark.Mark)

def realWord (z : SiteOffsets d R) (w : ClockRecord (ClockCube d R) s) : TrueWord d R s :=
  List.ofFn fun i => (w.2.1 i, shiftedKey z w.2.1 i, w.2.2 i, F (shiftedKey z w.2.1 i) (w.2.2 i))

theorem realWord_zero (u : Fin n → ClockCube d R) (m : Fin n → ↥s) :
    realWord F 0 ⟨n,u,m⟩ =
      List.ofFn fun i => (u i,ringKey u i,m i,readMarks F u m i) := by
  simp only [realWord,shiftedKey_zero,readMarks]

theorem realWord_empty (z : SiteOffsets d R) : realWord F z (clockEmpty s) = [] := by
  simp [realWord,clockEmpty]

theorem realWord_snoc (z : SiteOffsets d R) (w : ClockRecord (ClockCube d R) s)
    (x : ClockCube d R) (m : ↥s) :
    realWord F z (clockAppend s w x m) =
      realWord F z w ++
        [(x,(latticeSite x,z x + clockProfile w.2.1 x),m,F (latticeSite x,z x + clockProfile w.2.1 x) m)] := by
  unfold realWord clockAppend
  dsimp only
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [shiftedKey,Fin.snoc_castSucc,Fin.snoc_last,prevRings_snoc,prevRings_snoc_last]

end ClockGrid
end
end IsingStability.Stopped

