import ClockMeasureSandwich

/-! # The full real-time finite-dimensional laws on active windows -/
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
variable (S : Schedule d J h β) {I Y : Type} [Fintype I]

def extract (R : ℕ) (x : I → Span) (l : List Span)
    (z : (past d J h β l).Atom R) : I → Local d J h β R :=
  fun i => activeShot (shot d J h β l R z (x i))

theorem seeded_distribution (hd : 0 < d) (R : ℕ) (x : I → Span)
    (hx : ∀ i, seen (x i) (S.list 0)) (g : (I → Local d J h β R) → Y) (y : Y) :
    seedLaw (S.pathEvent R x g y) =
      ENNReal.ofReal (pushMass (g ∘ extract R x (S.list 0)) ((S.history 0).mass R) y) := by
  obtain ⟨F⟩ := thin hd J h β (S.ok 0) (S.ok R) (fun _ h => S.reach h (Nat.zero_le R))
  let Q := (g ∘ extract R x (S.list 0)) ∘ F.read R
  have he : ∀ᵐ t ∂seedLaw, ∀ i, S.path R t (x i) = activeShot (S.probe R (x i) t) :=
    ae_all_iff.mpr fun i => S.probe_ae hd (hx i) R
  have hf : S.pathEvent R x g y =ᵐ[seedLaw] {t | Q (S.tower.draw R t) = y} := by
    filter_upwards [he] with t ht
    have hw (i : I) : S.path R t (x i) =
        extract R x (S.list 0) (F.read R (S.tower.draw R t)) i := by
      erw [ht i,extract,F.keep _ (hx i) R (S.tower.draw R t)]
      unfold probe atCut atom
      erw [past_refl]
    change (g (fun i => S.path R t (x i)) = y) ↔ (Q (S.tower.draw R t) = y)
    rw [funext hw]
    rfl
  rw [measure_congr hf,(S.tower.fibre R Q y).2]
  change ENNReal.ofReal (pushMass Q ((S.history R).mass R) y) = _
  unfold Q
  rw [← pushMass_trans _ _ _ ((S.history R).total R).summable]
  erw [F.push]

theorem real_grid (hd : 0 < d) (R : ℕ) (x : I → Span) (l : List Span)
    (hl : valid l) (hx : ∀ i, seen (x i) l) (g : (I → Local d J h β R) → Y) (y : Y) :
    MeasurableSet (S.pathEvent R x g y) ∧
    seedLaw (S.pathEvent R x g y) =
      ENNReal.ofReal (pushMass (g ∘ extract R x l) ((past d J h β l).mass R) y) := by
  obtain ⟨T,rfl⟩ := start_grid hd J h β l hl
  exact ⟨(S.path_limit hd R x g y).1,
    (S.path_invariant T hd R x g y).trans (T.seeded_distribution hd R x hx g y)⟩

theorem real_fdd (hd : 0 < d) (R : ℕ) (x : I → Span) :
    ∃ l : List Span, valid l ∧ (∀ i, seen (x i) l) ∧
      ∀ (Y : Type) (g : (I → Local d J h β R) → Y) (y : Y),
        MeasurableSet (S.pathEvent R x g y) ∧ seedLaw (S.pathEvent R x g y) =
          ENNReal.ofReal (pushMass (g ∘ extract R x l) ((past d J h β l).mass R) y) := by
  obtain ⟨l,hl,hx⟩ := real_cuts x Finset.univ
  have h : ∀ i, seen (x i) l := fun i => hx i (Finset.mem_univ i)
  exact ⟨l,hl,h,fun _ g y => S.real_grid hd R x l hl h g y⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped
