import Cone25World
import EventOffset

/-! # The exact single-ring update with the true continuous mark and both initial states -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
open UniformMark

namespace Schedule
variable (S : Schedule d J h β) {t : Seed} {a b : Span}

theorem no_ring (hab : a ≤ b) (he : S.rings R a b t = clockEmpty _)
    (i : ClockCube d R) (hi : torusDepth (clockCentre d R) i < R+1) (c : Bool) :
    S.latticeSpin t b c (latticeSite i) = S.latticeSpin t a c (latticeSite i) := by
  have hw := S.rings_continue R hab t
  rw [he] at hw
  obtain ⟨X,hX,h⟩ := hw
  rw [S.latticeSpin_site,S.latticeSpin_site,show (S.cube R t b).2 = X from h]
  exact hX i hi c

theorem one_ring_bin (hab : a ≤ b) (i : ClockCube d R) (m : ↥(clockBins d J h β))
    (he : S.rings R a b t = clockAppend _ (clockEmpty _) i m)
    (hi : torusDepth (clockCentre d R) i < R) (c : Bool) (j : ClockCube d R)
    (hj : torusDepth (clockCentre d R) j < R+1) :
    S.latticeSpin t b c (latticeSite j) =
      heatRing (latticeProb J h β) (some (latticeSite i))
        (Midpoint.mark (clockBins d J h β) m.val) (S.latticeSpin t a c) (latticeSite j) := by
  have hw := S.rings_continue R hab t
  rw [he,clockContinue_append] at hw
  obtain ⟨X,⟨Y,hY,hX⟩,hstep⟩ := hw
  have hxy : X = Y := hX
  subst X
  rw [S.latticeSpin_site,hstep j hj c]
  by_cases hij : j = i
  · subst j
    have hp : torusProb J h β i (Y c) =
        latticeProb J h β (latticeSite i) (S.latticeSpin t a c) := by
      rw [latticeProb_site _ _ _ _ hj]
      unfold torusProb graphField
      have hf : (∑ l ∈ torusNbr i, spinSign (Y c l)) =
          ∑ l ∈ torusNbr i, spinSign ((S.latticeSpin t a c ∘ latticeSite) l) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hd := torusDepth_step (clockCentre d R) i l hl
        simp only [Function.comp_apply,S.latticeSpin_site,hY l (by omega) c]
      rw [hf]
    simp only [heatRing,Function.update_self,hp]
  · have hn : latticeSite j ≠ latticeSite i := fun h => hij (latticeSite_injective h)
    simp only [heatRing,Function.update_of_ne hij,Function.update_of_ne hn,
      S.latticeSpin_site,hY j hj c]

def actualMark (t : Seed) (v : Tape d) (a : Span)
    (i : ClockCube d R) (m : ↥(clockBins d J h β)) : Mark :=
  sampler _ (clockBins_bounds d J h β) v (latticeSite i,S.offset R t a i) m

theorem actual_entry (i : ClockCube d R) (m : ↥(clockBins d J h β))
    (he : S.rings R a b t = clockAppend _ (clockEmpty _) i m) (v : Tape d) :
    S.rawRings (sampler _ (clockBins_bounds d J h β) v) R a b t =
      [(i,(latticeSite i,S.offset R t a i),m,S.actualMark t v a i m)] := by
  rw [rawRings,he,realWord_snoc,realWord_empty,clockProfile_empty,add_zero]
  rfl

theorem one_ring (hab : a ≤ b) (i : ClockCube d R) (m : ↥(clockBins d J h β))
    (he : S.rings R a b t = clockAppend _ (clockEmpty _) i m)
    (hi : torusDepth (clockCentre d R) i < R) (c : Bool) (j : ClockCube d R)
    (hj : torusDepth (clockCentre d R) j < R+1)
    (hc : Clean (S.cube R t b).1) (v : Tape d) :
    S.latticeSpin t b c (latticeSite j) =
      heatRing (latticeProb J h β) (some (latticeSite i))
        (S.actualMark t v a i m).val (S.latticeSpin t a c) (latticeSite j) := by
  have hp : 0 < Midpoint.mass (clockBins d J h β) m.val := by
    rw [← S.rings_prefix R hab t,he,clockConcat_append,clockConcat_empty] at hc
    have hh := hc (Fin.last _)
    simp only [Fin.snoc_last] at hh
    exact hh
  have hu : ∀ z σ, latticeProb J h β z σ ∈ clockBins d J h β :=
    fun _ _ => clockBins_mem J h β _ _
  rw [ring_eq _ (heatThresholds_one _) _ hu]
  have hbin : bin _ (heatThresholds_one _) (S.actualMark t v a i m) = m :=
    redraw_bin _ _ (clockBins_bounds d J h β) _ _ hp
  rw [hbin]
  exact S.one_ring_bin hab i m he hi c j hj

end Schedule

end ClockGrid
end
end IsingStability.Stopped

