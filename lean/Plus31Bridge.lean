import Plus31Bound
import BDMatrixGibbs
import PhaseStatic

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {d L r : ℕ}

def directed (I : Finset (TorusSite d L)) : Edges ↥I :=
  Finset.univ.filter fun e => e.2.val ∈ torusNbr e.1.val

theorem en_induced (J : ℝ) (I : Finset (TorusSite d L)) (g : ↥I → ℝ) (x : Spin ↥I) :
    energy J (directed I) g x = -1 * inducedEnergy J I g x := by
  have he : field J (directed I) x = isingBond (fun i j => J * bdAdj I i j) x x / 2 := by
    rw [field,directed,Finset.sum_filter,Fintype.sum_prod_type,isingBond,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [bdAdj,Matrix.of_apply]
    split <;> ring
  rw [energy,he,inducedEnergy,isingEnergy]
  unfold mag
  ring

theorem frozen_mean (J h : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (f : Spin ↥I → ℝ) :
    (∑ x, frozenGibbs J h 1 I τ x * f x) = mean (energy J (directed I) (bdSiteField J h I τ)) f := by
  rw [frozenGibbs_bd J h 1 I τ hl hJ,bdExternal,bdLaw_induced J 1 I hJ]
  simp only [mean,bdNormalize,en_induced,div_mul_eq_mul_div,← Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def free (d r : ℕ) (J H : ℝ) :=
  mean (energy J (directed (phaseCube d r)) (fun _ => H)) (mag (phaseOrigin d r))

def shell (d r : ℕ) : Finset ↥(phaseCube d r) :=
  Finset.univ.filter fun i => (torusNbr i.val \ phaseCube d r).Nonempty

def liftField (J : ℝ) (i : ↥(phaseCube d r)) :=
  J * frozenField (phaseCube d r) (fun _ => true) i

theorem extfield (J H : ℝ) : bdSiteField J H (phaseCube d r) (fun _ => true) =
    augment (fun _ => H) (liftField J) (shell d r) := by
  funext i
  by_cases h : (torusNbr i.val \ phaseCube d r).Nonempty
  · simp [bdSiteField,augment,shell,h,liftField]
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  simp [bdSiteField,frozenField,augment,shell,he]

theorem lift_nn {J : ℝ} (hJ : 0 ≤ J) (i : ↥(phaseCube d r)) : 0 ≤ liftField J i := by
  apply mul_nonneg hJ
  simp [frozenField,spinSign]

end
end IsingStability.Stopped.Susc.Free.Light
