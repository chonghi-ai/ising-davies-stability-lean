import UniformMarkExternal
import ClockMeasureProcess

/-! # Lifting the actual seeded marginals and preserving their binned joint laws -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


open ClockGrid ClockPast
variable {d : ℕ} {J h β : ℝ} (S : Schedule d J h β)
    (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (x : Span)

abbrev Cubes (d : ℕ) := ∀ R, Joint (ClockCube d R)

def rebin (d : ℕ) (J h β : ℝ) (Q : Cubes d) : CubeLaws d J h β :=
  fun R => project (clockBins d J h β) (heatThresholds_one _) (Q R)

include hd hJ hβ in
theorem cube_lift :
    ∃ Q : Cubes d,
      CompatibleCubes d J h β x.val (uInfinity d J h β x.val) (rebin d J h β Q) ∧
      ∀ R, Marginal x.val (Q R) ∧
        Legal (torusProb J h β) (torusDepth (clockCentre d R)) (R+1) (Q R) ∧
        HasSum (terminal (clockCentre d R) (Q R)) (uInfinity d J h β x.val) ∧
        ∀ z, MeasurableSet {t | S.cube R t x = z} ∧
          seedLaw {t | S.cube R t x = z} =
            ENNReal.ofReal (clockJointMass _ (rebin d J h β Q R) z) := by
  obtain ⟨q,hq,he⟩ := S.cube_marginal hd hJ hβ x
  let s := clockBins d J h β
  have h1 : 1 ∈ s := heatThresholds_one _
  let Q : Cubes d := fun R => restore s h1 (q R)
  have hm (R) : Marginal x.val (Q R) :=
    restore_marginal s h1 (clockBins_bounds _ _ _ _) _ (q R) (hq.1 R).1 (hq.1 R).2.1
  have eq : rebin d J h β Q = q :=
    funext fun R => project_restore s h1 (clockBins_bounds _ _ _ _) x.val (q R)
      (hq.1 R).1 (hq.1 R).2.1
  refine ⟨Q,eq.symm ▸ hq,fun R => ⟨hm R,?_,?_,?_⟩⟩
  · exact restore_legal s h1 _ (clockBins_mem J h β) _ _ _ (hq.1 R).1 (hq.1 R).2.2.1
  · refine (hq.1 R).2.2.2.congr_fun fun n => ?_
    have hp : project s h1 (Q R) = q R := congrFun eq R
    rw [← hp]
    exact (project_terminal s h1 _ _ _ (hm R) n).symm
  · rw [eq]
    exact he R

end UniformMark
end
end IsingStability.Stopped
