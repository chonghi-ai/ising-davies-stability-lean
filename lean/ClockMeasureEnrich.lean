import ClockGridMarginal

/-! # Enlarging a schedule to include prescribed real observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

theorem start_grid (hd : 0 < d) (J h β : ℝ) (l₀ : List Span) (hl₀ : valid l₀) :
    ∃ S : Schedule d J h β, S.list 0 = l₀ := by
  let _ : Nonempty Time := ⟨⟨0,le_rfl⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Time
  let A := {l : List Span // valid l}
  have e (n : ℕ) (l : A) : ∃ k : A, seen (asSpan (f n)) k.val ∧
      Nonempty (Refines d J h β k.val l.val) := by
    obtain ⟨k,hk,hq,hp⟩ := insert_time hd J h β (asSpan (f n)) l.val l.property
    exact ⟨⟨k,hk⟩,hq,hp⟩
  let a : ℕ → A := Nat.rec ⟨l₀,hl₀⟩ (fun n l => (e n l).choose)
  have hn (n) : seen (asSpan (f n)) (a (n+1)).val ∧
      Nonempty (Refines d J h β (a (n+1)).val (a n).val) := (e n (a n)).choose_spec
  refine ⟨⟨fun n => (a n).val,fun n => (a n).property,fun n => (hn n).2.some,fun q => ?_⟩,rfl⟩
  obtain ⟨n,rfl⟩ := hf q
  exact ⟨n+1,(hn n).1⟩

namespace Schedule
variable (S : Schedule d J h β)

def atCut (n R : ℕ) (hR : R ≤ n) (q : Span) (t : Seed) : Shot d J h β R :=
  shot d J h β (S.list n) R (S.atom n R hR t) q

theorem cut_step (n R : ℕ) (hR : R ≤ n) (q : Span) (hq : seen q (S.list n))
    (t : Seed) : S.atCut n R hR q t = S.atCut (n+1) R (hR.trans (Nat.le_succ _)) q t := by
  let z := S.tower.draw (n+1) t
  let w := (S.history (n+1)).clip n (n+1) (Nat.le_succ _) z
  have hh : S.tower.draw n t = (S.next n).read n w := (S.tower.compatible n t).symm
  unfold atCut atom
  erw [hh,past_clip, (S.next n).keep _ hq,past_clip]
  erw [past_clip]
  exact (congrFun (clipAtom_trans (clockBins d J h β) (clockInclude d hR) (clockInclude d (Nat.le_succ n))) _).trans
    (by rw [show (clockInclude d hR).trans (clockInclude d (Nat.le_succ n)) =
      clockInclude d (hR.trans (Nat.le_succ n)) from
      Function.Embedding.ext (clockInclude_trans hR (Nat.le_succ n))])

theorem cut_eq {n m R : ℕ} (hR : R ≤ n) (hnm : n ≤ m) (q : Span)
    (hq : seen q (S.list n)) (t : Seed) :
    S.atCut n R hR q t = S.atCut m R (hR.trans hnm) q t := by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih => exact ih.trans (S.cut_step m R _ q (S.reach hq h) t)


def probe (R : ℕ) (x : Span) (t : Seed) : Shot d J h β R := S.atCut R R le_rfl x t

theorem probe_advance {x : Span} (hx : seen x (S.list 0)) {n R : ℕ} (hn : R ≤ n) (t : Seed) :
    S.probe R x t = S.atCut n R hn x t := S.cut_eq _ hn x (S.reach hx (Nat.zero_le _)) t

theorem probe_between {x : Span} (hx : seen x (S.list 0)) (R : ℕ) (p q : Time)
    (hp : stamp p ≤ x.val) (hq : x.val ≤ stamp q) (t : Seed) :
    Follows (S.sample R p t) (S.probe R x t) ∧ Follows (S.probe R x t) (S.sample R q t) := by
  obtain ⟨n,⟨hn,h1⟩,_,h2⟩ := ((S.cofinal R p).and (S.cofinal R q)).exists
  rw [S.sample_eq hn p h1,S.sample_eq hn q h2,S.probe_advance hx hn]
  have h3 := S.reach hx (Nat.zero_le n)
  exact ⟨follows_shot (S.ok n) h1 h3 hp _ (S.atom_pos _ _ _ _),
    follows_shot (S.ok n) h3 h2 hq _ (S.atom_pos _ _ _ _)⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped
