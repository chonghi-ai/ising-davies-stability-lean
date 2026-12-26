import MSWGap
import FrozenBoundary

/-! # Dirichlet form of the full finite-torus heat bath -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def edge (i : TorusSite d L) (x : Spin (TorusSite d L)) :=
  gibbsProb J 0 β x * isingRate β (torusLoss J 0 i x)

theorem edge_pos (i : TorusSite d L) (x : Spin (TorusSite d L)) : 0 < edge J β i x :=
  mul_pos (gibbsProb_pos _ _ _ _) (isingRate_pos _ _)

def energy (f : Spin (TorusSite d L) → ℝ) :=
  ∑ i, ∑ x, edge J β i x * (f (fullFlip i x) - f x)^2 / 2

theorem energy_nonneg (f : Spin (TorusSite d L) → ℝ) : 0 ≤ energy J β f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (edge_pos _ _ _ _).le (sq_nonneg _)) (by norm_num)

theorem energy_const (f : Spin (TorusSite d L) → ℝ) (he : energy J β f ≤ 0)
    (x y : Spin (TorusSite d L)) : f x = f y := by
  apply spin_flip_const
  intro i z
  have hz (j : TorusSite d L) (v : Spin (TorusSite d L)) :
      0 ≤ edge J β j v * (f (fullFlip j v) - f v)^2 / 2 :=
    div_nonneg (mul_nonneg (edge_pos _ _ _ _).le (sq_nonneg _)) (by norm_num)
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun v _ => hz j v)).mp
      (le_antisymm he (energy_nonneg _ _ _)) i (Finset.mem_univ i)
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hz i v)).mp hs z
    (Finset.mem_univ z)
  by_contra hn
  exact (div_pos (mul_pos (edge_pos J β i z)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) (by norm_num : (0:ℝ) < 2)).ne' ht

include hl

theorem edge_flip (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    edge J β i (fullFlip i x) = edge J β i x := (gibbs_balance hl _ _ _ _ _).symm

theorem energy_eq (f : Spin (TorusSite d L) → ℝ) :
    energy J β f = ∑ x, gibbsProb J 0 β x * f x * (-heatQ (torusProb J 0 β) f x) := by
  simp only [torus_heatQ_apply,← Finset.sum_neg_distrib, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A (x : Spin (TorusSite d L)) := gibbsProb J 0 β x * f x *
    (-(isingRate β (torusLoss J 0 i x) * (f (fullFlip i x) - f x)))
  have hh : (∑ x, A x) = ∑ x, (A x + A (fullFlip i x)) / 2 := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp]
    ring
  rw [hh]
  refine Finset.sum_congr rfl fun x _ => ?_
  have ha (y) : A y = edge J β i y * f y * (f y - f (fullFlip i y)) := by
    unfold A edge
    ring
  rw [ha,ha,edge_flip hl,fullFlip_involutive]
  ring

end Susc
end
end IsingStability.Stopped

