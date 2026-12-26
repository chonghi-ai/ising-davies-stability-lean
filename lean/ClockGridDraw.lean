import ClockGridTower

/-! # Samples on nested grids are exactly consistent at every seed -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

namespace Schedule
variable (S : Schedule d J h β)

def atom (n R : ℕ) (hR : R ≤ n) (t : Seed) :=
  (S.history n).clip R n hR (S.tower.draw n t)

def read (n R : ℕ) (hR : R ≤ n) (q : Time) (t : Seed) : Shot d J h β R :=
  shot d J h β (S.list n) R (S.atom n R hR t) (asSpan q)

theorem read_step (n R : ℕ) (hR : R ≤ n) (q : Time) (hq : seen (asSpan q) (S.list n))
    (t : Seed) : S.read n R hR q t = S.read (n+1) R (hR.trans (Nat.le_succ _)) q t := by
  let z := S.tower.draw (n+1) t
  let w := (S.history (n+1)).clip n (n+1) (Nat.le_succ _) z
  have hh : S.tower.draw n t = (S.next n).read n w := (S.tower.compatible n t).symm
  unfold read atom
  erw [hh,past_clip, (S.next n).keep _ hq,past_clip]
  erw [past_clip]
  exact (congrFun (clipAtom_trans (clockBins d J h β) (clockInclude d hR) (clockInclude d (Nat.le_succ n))) _).trans
    (by rw [show (clockInclude d hR).trans (clockInclude d (Nat.le_succ n)) =
      clockInclude d (hR.trans (Nat.le_succ n)) from
      Function.Embedding.ext (clockInclude_trans hR (Nat.le_succ n))])

theorem read_eq {n m R : ℕ} (hR : R ≤ n) (hnm : n ≤ m) (q : Time)
    (hq : seen (asSpan q) (S.list n)) (t : Seed) :
    S.read n R hR q t = S.read m R (hR.trans hnm) q t := by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih => exact ih.trans (S.read_step m R _ q (S.reach hq h) t)

def stage (R : ℕ) (q : Time) := (S.cofinal R q).exists.choose

theorem stage_ok (R : ℕ) (q : Time) :
    R ≤ S.stage R q ∧ seen (asSpan q) (S.list (S.stage R q)) := (S.cofinal R q).exists.choose_spec

def sample (R : ℕ) (q : Time) (t : Seed) : Shot d J h β R :=
  S.read _ R (S.stage_ok R q).1 q t

theorem sample_eq {n R : ℕ} (hR : R ≤ n) (q : Time) (hq : seen (asSpan q) (S.list n))
    (t : Seed) : S.sample R q t = S.read n R hR q t := by
  rcases le_total (S.stage R q) n with h|h
  · exact S.read_eq _ h q (S.stage_ok R q).2 t
  exact (S.read_eq hR h q hq t).symm

end Schedule

end ClockGrid
end
end IsingStability.Stopped

