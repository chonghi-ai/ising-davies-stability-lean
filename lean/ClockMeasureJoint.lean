import ClockMeasureCube

/-! # All finite-dimensional distributions for complete cube observations -/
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

def snapshots (x : I → Span) (l : List Span) {R : ℕ}
    (z : (past d J h β l).Atom R) : I → Shot d J h β R :=
  fun i => shot d J h β l R z (x i)

theorem cube_grid (hd : 0 < d) (R : ℕ) (x : I → Span) (l : List Span)
    (hl : valid l) (hx : ∀ i, seen (x i) l) (g : (I → Shot d J h β R) → Y) (y : Y) :
    MeasurableSet {t | g (fun i => S.cube R t (x i)) = y} ∧
    seedLaw {t | g (fun i => S.cube R t (x i)) = y} =
      ENNReal.ofReal (pushMass (g ∘ snapshots x l) ((past d J h β l).mass R) y) := by
  let U := wide d R
  let H := past d J h β l
  let F (z : I → Local d J h β U) := g (fun i => whole (R := R) (z i))
  obtain ⟨hm,he⟩ := S.real_grid hd U x l hl hx F y
  refine ⟨hm,he.trans ?_⟩
  have h : F ∘ extract U x l = (g ∘ snapshots x l) ∘ H.clip R U (le_wide d R) := by
    funext z
    apply congrArg g
    funext i
    exact (past_clip l R U (le_wide d R) z (x i)).symm
  rw [h]
  erw [← pushMass_trans _ _ _ (H.total U).summable,H.project]

theorem cube_fdd (hd : 0 < d) (R : ℕ) (x : I → Span) :
    ∃ l : List Span, valid l ∧ (∀ i, seen (x i) l) ∧
      ∀ (Y : Type) (g : (I → Shot d J h β R) → Y) (y : Y),
        MeasurableSet {t | g (fun i => S.cube R t (x i)) = y} ∧
        seedLaw {t | g (fun i => S.cube R t (x i)) = y} =
          ENNReal.ofReal (pushMass (g ∘ snapshots x l) ((past d J h β l).mass R) y) := by
  obtain ⟨l,hl,hx⟩ := real_cuts x Finset.univ
  have h : ∀ i, seen (x i) l := fun i => hx i (Finset.mem_univ i)
  exact ⟨l,hl,h,fun _ g y => S.cube_grid hd R x l hl h g y⟩

theorem cube_map (hd : 0 < d) (R : ℕ) (x : I → Span) (l : List Span)
    (hl : valid l) (hx : ∀ i, seen (x i) l) [MeasurableSpace Y]
    (g : (I → Shot d J h β R) → Y) :
    let F := fun t => g (fun i => S.cube R t (x i))
    Measurable F ∧ ∀ A : Set Y, MeasurableSet A →
      (seedLaw.map F) A = ENNReal.ofReal
        (pushMass (fun z => g (snapshots x l z) ∈ A) ((past d J h β l).mass R) True) := by
  intro F
  have hm : Measurable F := S.path_measurable hd (wide d R) x
    (fun z => g (fun i => whole (R := R) (z i)))
  refine ⟨hm,fun A hA => ?_⟩
  rw [Measure.map_apply hm hA]
  have he := (S.cube_grid hd R x l hl hx (fun z => g z ∈ A) True).2
  simpa only [eq_iff_iff,iff_true,Set.preimage,F,Function.comp_def] using he

end Schedule

end ClockGrid
end
end IsingStability.Stopped
