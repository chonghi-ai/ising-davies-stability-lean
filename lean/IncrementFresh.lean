import IncrementRead

/-! # The new word is independent of every function of finitely many prior observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}

namespace Schedule
variable (S : Schedule d J h β) {I X Y : Type} [Fintype I]

theorem fresh (hd : 0 < d) (R : ℕ) (x : I → Span) {a b : Span} (hab : a < b)
    (hx : ∀ i, x i ≤ a) (f : (I → Shot d J h β R) → X) (g : Record d J h β R → Y)
    (u : X) (v : Y) :
    MeasurableSet {t | f (fun i => S.cube R t (x i)) = u ∧ g (S.rings R a b t) = v} ∧
    seedLaw {t | f (fun i => S.cube R t (x i)) = u ∧ g (S.rings R a b t) = v} =
      seedLaw {t | f (fun i => S.cube R t (x i)) = u} *
        ENNReal.ofReal (pushMass g (clockRecordWeight _ (b.val-a.val)) v) := by
  obtain ⟨l,hl,rfl,hc⟩ := past_cuts x hx
  have hh : valid (b::l) := ⟨hl,hab⟩
  have hgrid := S.cube_grid hd R (withEnds x (top l) b) (b::l) hh
    (withEnds_seen hc b) (readEnds f g) (u,v)
  have e : {t | readEnds f g (fun i => S.cube R t (withEnds x (top l) b i)) = (u,v)} =
      {t | f (fun i => S.cube R t (x i)) = u ∧ g (S.rings R (top l) b t) = v} := by
    ext t
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  rw [e,readEnds_mass hh hc] at hgrid
  rw [(S.cube_grid hd R x l hl hc f u).2]
  refine ⟨hgrid.1,hgrid.2.trans ?_⟩
  exact ENNReal.ofReal_mul (pushMass_nonneg _ ((past d J h β l).nonneg R) _)

theorem segment_law (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a < b)
    (g : Record d J h β R → Y) (v : Y) :
    MeasurableSet {t | g (S.rings R a b t) = v} ∧
    seedLaw {t | g (S.rings R a b t) = v} =
      ENNReal.ofReal (pushMass g (clockRecordWeight _ (b.val-a.val)) v) := by
  simpa using S.fresh hd R (fun _ : Unit => a) hab (fun _ => le_rfl) (fun _ => ()) g () v

end Schedule

end ClockGrid
end
end IsingStability.Stopped
