import FrozenLimit
import OddSite

/-! # Unweighted and heat-bath Dirichlet forms with a fixed exterior -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def flatFlipForm (F : Spin ↥I → ℝ) : ℝ :=
  (∑ y, ∑ i, frozenGibbs J h β I τ y * (F (fullFlip i y) - F y)^2) / 2

def frozenDirichlet (F G : Spin ↥I → ℝ) : ℝ :=
  (∑ y, ∑ i, frozenGibbs J h β I τ y * frozenRate J h β I τ i y *
    ((F (fullFlip i y) - F y) * (G (fullFlip i y) - G y))) / 2

def frozenEnt (f : Spin ↥I → ℝ) : ℝ :=
  ∑ y, frozenGibbs J h β I τ y * (f y * Real.log (f y))

/-- Normalized functions suffice. Our convention is γ Ent(F²) ≤ 2 D(F). -/
def FrozenLSI (γ : ℝ) : Prop :=
  ∀ F : Spin ↥I → ℝ, (∑ y, frozenGibbs J h β I τ y * F y ^ 2) = 1 →
    γ * frozenEnt J h β I τ (fun y => F y ^ 2) ≤ 2 * flatFlipForm J h β I τ F

theorem flatFlipForm_compare (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (F : Spin ↥I → ℝ) :
    rateFloor d J h β * flatFlipForm J h β I τ F ≤ frozenDirichlet J h β I τ F F := by
  unfold flatFlipForm frozenDirichlet
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => ?_
  have hr : rateFloor d J h β ≤ frozenRate J h β I τ i y :=
    torus_rate_floor J h β hl hJ hb _ _
  rw [← sq,← mul_assoc,mul_comm (rateFloor _ _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (frozenGibbs_nonneg _ _ _ _ _ _)) (sq_nonneg _)

theorem frozenDirichlet_comm (F G : Spin ↥I → ℝ) :
    frozenDirichlet J h β I τ F G = frozenDirichlet J h β I τ G F := by
  unfold frozenDirichlet
  congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (F _ - F _)]

theorem frozenDirichlet_eq (hl : 3 ≤ L) (F G : Spin ↥I → ℝ) :
    frozenDirichlet J h β I τ F G =
    -∑ y, frozenGibbs J h β I τ y * (heatQ (frozenProb J h β I τ) F y * G y) := by
  let a := frozenGibbs J h β I τ
  let r := frozenRate J h β I τ
  let b (i : ↥I) (y : Spin ↥I) := a y * r i y * ((F (fullFlip i y) - F y) * G y)
  have he (i : ↥I) (y : Spin ↥I) :
      a y * r i y * ((F (fullFlip i y) - F y) * (G (fullFlip i y) - G y)) =
      -(b i (fullFlip i y)) - b i y := by
    unfold b a r
    rw [← frozenRate_balance J h β I τ hl i y,fullFlip_involutive]
    ring
  simp only [frozenDirichlet,frozen_heatQ_apply,Finset.sum_mul,Finset.mul_sum]
  simp only [a,r] at he
  simp only [he,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  have hsum : (∑ y, ∑ i, b i (fullFlip i y)) = ∑ y, ∑ i, b i y := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun y i => b i y)]
    exact Finset.sum_congr rfl (fun i _ => (fullFlip i).sum_comp (b i))
  rw [hsum,show ∀ x : ℝ, (-x - x) / 2 = -x from fun x => by ring]
  simp only [b,a,r,mul_assoc]

end
end IsingStability.Stopped
