import Cone25Full
import RefreshExternal

/-! # Read all lattice spins from a single family of coherent paths -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
open UniformMark

def innerRadius (z : Fin d → ℤ) : ℕ := (∑ i, (z i).natAbs) + 1

def innerSite (z : Fin d → ℤ) : ClockCube d (innerRadius z) :=
  fun i => reduceCoord (by omega) (z i)

theorem innerSite_lattice (z : Fin d → ℤ) : latticeSite (innerSite z) = z := by
  funext i
  have hs : (z i).natAbs < innerRadius z :=
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => (z j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  change signedCoord (⟨0,by omega⟩ : Fin (2*innerRadius z+3)) (reduceCoord _ (z i)) = z i
  unfold signedCoord
  dsimp only
  rw [reduceCoord_val _ _ (by omega)]
  split_ifs <;> omega

theorem innerSite_depth (z : Fin d → ℤ) :
    torusDepth (clockCentre d (innerRadius z)) (innerSite z) < innerRadius z := by
  rw [torusDepth_signed]
  change (∑ i, (latticeSite (innerSite z) i).natAbs) < innerRadius z
  rw [innerSite_lattice]
  exact Nat.lt_succ_self _

theorem latticeSite_centre (d R : ℕ) : latticeSite (clockCentre d R) = 0 := by
  funext i
  simp only [latticeSite,clockCentre,signedCoord,Pi.zero_apply]
  split_ifs <;> omega

/-- Evaluate the heat bath in a chart strictly larger than the site depth. -/
def latticeProb (J h β : ℝ) (z : Fin d → ℤ) (σ : Spin (Fin d → ℤ)) :=
  torusProb J h β (innerSite z) (σ ∘ latticeSite)

theorem latticeProb_site (J h β : ℝ) (i : ClockCube d R)
    (hi : torusDepth (clockCentre d R) i < R+1) (σ : Spin (Fin d → ℤ)) :
    latticeProb J h β (latticeSite i) σ = torusProb J h β i (σ ∘ latticeSite) := by
  let z := latticeSite i
  let U := max (innerRadius z) R
  have hl : innerRadius z ≤ U := le_max_left _ _
  have hr : R ≤ U := le_max_right _ _
  have he : clockInclude d hl (innerSite z) = clockInclude d hr i := by
    apply latticeSite_injective
    rw [latticeSite_include,latticeSite_include,innerSite_lattice]
  have lift {M : ℕ} (hm : M ≤ U) (j : ClockCube d M)
      (hj : torusDepth (clockCentre d M) j < M+1) :
      torusProb J h β j (σ ∘ latticeSite) =
      torusProb J h β (clockInclude d hm j) (σ ∘ latticeSite) := by
    have hf : (σ ∘ latticeSite) ∘ (clockInclude d hm) = (σ ∘ latticeSite) := by
      funext k
      simp only [Function.comp_apply,latticeSite_include]
    exact (congrArg (torusProb J h β j) hf.symm).trans
      (clockInclude_prob hm J h β j hj _)
  exact (lift hl (innerSite z) (Nat.lt_succ_of_lt (innerSite_depth z))).trans
    ((congrArg (fun a => torusProb J h β a (σ ∘ latticeSite)) he).trans (lift hr i hi).symm)

namespace Schedule
variable (S : Schedule d J h β)

def latticeSpin (t : Seed) (x : Span) (b : Bool) (z : Fin d → ℤ) :=
  (S.cube (innerRadius z) t x).2 b (innerSite z)

theorem latticeSpin_site (t : Seed) (x : Span) (b : Bool) (i : ClockCube d R) :
    S.latticeSpin t x b (latticeSite i) = (S.cube R t x).2 b i := by
  let z := latticeSite i
  let U := max (innerRadius z) R
  have hl : innerRadius z ≤ U := le_max_left _ _
  have hr : R ≤ U := le_max_right _ _
  have he : clockInclude d hl (innerSite z) = clockInclude d hr i := by
    apply latticeSite_injective
    rw [latticeSite_include,latticeSite_include,innerSite_lattice]
  change (S.cube (innerRadius z) t x).2 b (innerSite z) = _
  rw [S.cube_restrict hl,S.cube_restrict hr]
  exact congrArg ((S.cube U t x).2 b) he

theorem latticeSpin_centre (ω : Space d) (x : Span) (b : Bool) :
    S.latticeSpin ω.1 x b 0 = centre S x.val ω b := by
  have hx : (⟨max x.val 0,le_max_right _ _⟩ : Span) = x :=
    Subtype.ext (max_eq_left x.property)
  rw [← latticeSite_centre d 0,S.latticeSpin_site,centre,hx]

theorem latticeSpin_event (hd : 0 < d) (b : Bool) (z : Fin d → ℤ) (B : Set Bool) :
    MeasurableSet {p : Span × Seed | S.latticeSpin p.2 p.1 b z ∈ B} :=
  S.cube_joint_event hd (innerRadius z) (fun a => a.2 b (innerSite z) ∈ B)

theorem latticeSpin_joint (hd : 0 < d) :
    Measurable (fun p : Span × Seed => S.latticeSpin p.2 p.1) :=
  Measurable.of_eval fun b => Measurable.of_eval fun z =>
    fun {_} _ => S.latticeSpin_event hd b z _

end Schedule

end ClockGrid
end
end IsingStability.Stopped

