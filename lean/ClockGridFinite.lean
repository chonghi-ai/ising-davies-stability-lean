import ClockGridSub

/-! # Exact interval realization of every finite rational grid -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

namespace Schedule
variable (S : Schedule d J h β)

theorem zero_seen (l : List Span) : seen origin l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact Or.inr ih

theorem all_seen (l : List Time) : ∀ᶠ n in atTop, Contains (l.map asSpan) (S.list n) := by
  induction l with
  | nil =>
    refine .of_forall fun n t ht => ?_
    rw [show t = origin from ht]
    exact zero_seen _
  | cons a l ih =>
    filter_upwards [ih,S.cofinal 0 a] with n hn ha
    intro t ht
    rcases (show t = asSpan a ∨ seen t (l.map asSpan) from ht) with rfl|h
    · exact ha.2
    exact hn t h

theorem atom_pos (n R : ℕ) (hR : R ≤ n) (t : Seed) :
    0 < (S.history n).mass R (S.atom n R hR t) := by
  let H := S.history n
  have hp : 0 < H.mass n (S.tower.draw n t) := (S.tower.part n).positive t
  have he := pushMass_lower (H.clip R n hR) (H.total n).summable (H.nonneg n)
    (S.tower.draw n t)
  rw [H.project] at he
  exact hp.trans_le he

theorem finite (hd : 0 < d) (R : ℕ) (l : List Time) (hl : valid (l.map asSpan)) :
    ∃ (n : ℕ) (f : S.tower.A n → (past d J h β (l.map asSpan)).Atom R),
      pushMass f (S.tower.wt n) = (past d J h β (l.map asSpan)).mass R ∧
      (∀ x : S.tower.A n, ∃ a : ℝ, 0 ≤ a ∧ a + S.tower.wt n x ≤ 1 ∧
        ∀ t : Seed, S.tower.draw n t = x ↔ t.val ∈ Set.Ico a (a + S.tower.wt n x)) ∧
      ∀ (q : Time), seen (asSpan q) (l.map asSpan) → ∀ t : Seed,
        S.sample R q t = shot d J h β (l.map asSpan) R (f (S.tower.draw n t)) (asSpan q) := by
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop R).and (S.all_seen l)).exists
  obtain ⟨F⟩ := thin hd J h β hl (S.ok n) hn'
  refine ⟨n,F.read R ∘ (S.history n).clip R n hn,?_,S.tower.uniform n,fun q hq t => ?_⟩
  · change pushMass _ ((S.history n).mass n) = _
    erw [← pushMass_trans _ _ _ ((S.history n).total _).summable,(S.history n).project,F.push]
  exact (S.sample_eq hn q (hn' _ hq) t).trans (F.keep _ hq R _).symm

theorem restrict {R U : ℕ} (hr : R ≤ U) (q : Time) (t : Seed) :
    S.sample R q t = clipAtom _ (clockInclude d hr) (S.sample U q t) := by
  obtain ⟨n,hu,hq⟩ := (S.cofinal U q).exists
  rw [S.sample_eq (hr.trans hu) q hq, S.sample_eq hu q hq]
  unfold read atom
  erw [past_clip,past_clip]
  symm
  exact (congrFun (clipAtom_trans (clockBins d J h β) (clockInclude d hr) (clockInclude d hu)) _).trans
    (by rw [show (clockInclude d hr).trans (clockInclude d hu) =
      clockInclude d (hr.trans hu) from Function.Embedding.ext (clockInclude_trans hr hu)])

end Schedule

end ClockGrid
end
end IsingStability.Stopped

