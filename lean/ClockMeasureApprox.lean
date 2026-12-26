import ClockMeasureCuts
import ClockMeasureLimits

/-! # Rational right approximations preserve the law across schedules -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


def approach (x : Span) (n : ℕ) : Time :=
  (between_times x.property (lt_add_of_pos_right x.val
    (show 0 < 1 / ((n:ℝ)+1) by positivity))).choose

theorem approach_right (x : Span) (y : ℝ) (hy : x.val < y) :
    ∀ᶠ n in atTop, x.val < stamp (approach x n) ∧ stamp (approach x n) < y := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(y-x.val))
  filter_upwards [eventually_ge_atTop m] with n hn
  have h : 1/(y-x.val) < (n:ℝ)+1 :=
    (hm.trans_le (Nat.cast_le.mpr hn)).trans (lt_add_one _)
  have hw : (1:ℝ)/((n:ℝ)+1) < y-x.val := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hy)).mp h
  have hz := (between_times x.property (lt_add_of_pos_right x.val
    (show 0 < 1 / ((n:ℝ)+1) by positivity))).choose_spec
  exact ⟨hz.1,hz.2.trans (by linarith)⟩

namespace Schedule
variable (S T : Schedule d J h β) {I Y : Type} [Fintype I]

def activeShot {R : ℕ} (z : Shot d J h β R) : Local d J h β R :=
  (z.1,fun v i => z.2 v i.val)

def readEvent (R : ℕ) (q : I → Time) (g : (I → Local d J h β R) → Y) (y : Y) : Set Seed :=
  {t | g (fun i => S.localState R t (q i)) = y}

theorem read_invariant (hd : 0 < d) (R : ℕ) (q : I → Time)
    (g : (I → Local d J h β R) → Y) (y : Y) :
    MeasurableSet (S.readEvent R q g y) ∧
    seedLaw (S.readEvent R q g y) = seedLaw (T.readEvent R q g y) := by
  obtain ⟨l,hl,hq⟩ := rational_cuts q Finset.univ
  let L := l.map asSpan
  let F (z : (past d J h β L).Atom R) :=
    g (fun i => activeShot (shot d J h β L R z (asSpan (q i))))
  have h (U : Schedule d J h β) : MeasurableSet (U.readEvent R q g y) ∧
      seedLaw (U.readEvent R q g y) = ENNReal.ofReal (pushMass F ((past d J h β L).mass R) y) := by
    obtain ⟨f,hf,_,hg⟩ := U.rational_grid hd R l hl
    have he : U.readEvent R q g y = {t | F (f t) = y} := by
      have he' (t : Seed) : (fun i => U.localState R t (q i)) =
          fun i => activeShot (shot d J h β L R (f t) (asSpan (q i))) :=
        funext fun i => congrArg activeShot (hf (q i) (hq i (Finset.mem_univ i)) t)
      exact Set.ext fun t => by simp only [readEvent,Set.mem_ofPred_eq,he',F]
    rw [he]
    exact hg _ F y
  exact ⟨(h S).1,(h S).2.trans (h T).2.symm⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped
