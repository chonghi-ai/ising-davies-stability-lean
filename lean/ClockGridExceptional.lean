import ClockGridIncrement

/-! # A single interval-null exceptional set for all rational cuts and all spatial windows -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

namespace Schedule
variable (S : Schedule d J h β)

def immediate (R : ℕ) (q : Time) (t : Seed) : Prop :=
  ∀ r, q < r → S.count R t q < S.count R t r

theorem immediate_null (hd : 0 < d) (R : ℕ) (q : Time) : Null (S.immediate R q) := by
  intro ε hε
  let C := (Fintype.card (ClockCube d R) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hδ : 0 < ε / (C+1) := by positivity
  obtain ⟨r,hr,hr'⟩ := between_times (asSpan q).property
    (show stamp q < stamp q + ε / (C+1) from lt_add_of_pos_right _ hδ)
  obtain ⟨n,f,hf,hcut⟩ := S.increment hd R q r (stamp_mono.mp hr)
  refine cover_outside S.tower n f (clockEmpty _) _ ?_ ?_
  · intro t ht he
    have hk := hcut t
    rw [he] at hk
    exact (ht r (stamp_mono.mp hr)).ne (by simpa only [clockEmpty,Nat.add_zero] using hk.symm)
  rw [hf]
  simp only [clockRecordWeight,orderedClockMass,clockEmpty,cellProduct,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  rw [Finset.prod_eq_one (fun i _ => Fin.elim0 i),mul_one]
  change 1 - Real.exp (-(C * (stamp r - stamp q))) ≤ ε
  have hsmall := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp
    (show stamp r - stamp q < ε/(C+1) by linarith)
  linarith [Real.add_one_le_exp (-(C * (stamp r - stamp q)))]

def exceptional (t : Seed) : Prop := ∃ k : ℕ × Time, S.immediate k.1 k.2 t

theorem exceptional_null (hd : 0 < d) : Null S.exceptional := by
  let _ : Nonempty Time := ⟨⟨0,le_rfl⟩⟩
  exact null_any (I := ℕ × Time) (E := fun k => S.immediate k.1 k.2)
    (fun k => S.immediate_null hd k.1 k.2)

theorem flat_at {t : Seed} (ht : ¬ S.exceptional t) (R : ℕ) (q : Time) :
    ∃ r, q < r ∧ ∀ p, q ≤ p → p ≤ r → S.localState R t p = S.localState R t q := by
  have h : ¬ ∀ r, q < r → S.count R t q < S.count R t r :=
    fun he => ht ⟨(R,q),he⟩
  push Not at h
  obtain ⟨r,hr,hn⟩ := h
  exact ⟨r,hr,fun p hp hu => S.same
    (le_antisymm ((S.count_mono R t hu).trans hn) (S.count_mono R t hp))⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

