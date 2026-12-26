import ClockMeasureProcess

/-! # A single real-time process with arbitrary mixed space-time cylinders -/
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

def mixed (r : I → ℕ) (x : I → Span) (t : Seed) : ∀ i, Shot d J h β (r i) :=
  fun i => S.cube (r i) t (x i)

def mixedRead (r : I → ℕ) (x : I → Span) (l : List Span) {R : ℕ}
    (hr : ∀ i, r i ≤ R) (z : (past d J h β l).Atom R) : ∀ i, Shot d J h β (r i) :=
  fun i => clipAtom _ (clockInclude d (hr i)) (shot d J h β l R z (x i))

theorem mixed_grid (hd : 0 < d) (r : I → ℕ) (x : I → Span) (l : List Span)
    (hl : valid l) (hx : ∀ i, seen (x i) l) {R : ℕ} (hr : ∀ i, r i ≤ R)
    (g : (∀ i, Shot d J h β (r i)) → Y) (y : Y) :
    MeasurableSet {t | g (S.mixed r x t) = y} ∧
    seedLaw {t | g (S.mixed r x t) = y} =
      ENNReal.ofReal (pushMass (g ∘ mixedRead r x l hr) ((past d J h β l).mass R) y) := by
  let G (a : I → Shot d J h β R) := g (fun i => clipAtom _ (clockInclude d (hr i)) (a i))
  have he : S.mixed r x = fun t i => clipAtom _ (clockInclude d (hr i)) (S.cube R t (x i)) :=
    funext fun t => funext fun i => S.cube_restrict (hr i) t (x i)
  rw [he]
  exact S.cube_grid hd R x l hl hx G y

theorem mixed_fdd (hd : 0 < d) (r : I → ℕ) (x : I → Span) :
    ∃ l : List Span, valid l ∧ (∀ i, seen (x i) l) ∧
      ∃ (R : ℕ) (hr : ∀ i, r i ≤ R), ∀ (Y : Type) (g : (∀ i, Shot d J h β (r i)) → Y) (y : Y),
        MeasurableSet {t | g (S.mixed r x t) = y} ∧
        seedLaw {t | g (S.mixed r x t) = y} =
          ENNReal.ofReal (pushMass (g ∘ mixedRead r x l hr) ((past d J h β l).mass R) y) := by
  obtain ⟨l,hl,hw⟩ := real_cuts x Finset.univ
  have hx : ∀ i, seen (x i) l := fun i => hw i (Finset.mem_univ i)
  have hr : ∀ i, r i ≤ Finset.univ.sup r := fun i => Finset.le_sup (f := r) (Finset.mem_univ i)
  exact ⟨l,hl,hx,_,hr,fun _ g y => S.mixed_grid hd r x l hl hx hr g y⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped
