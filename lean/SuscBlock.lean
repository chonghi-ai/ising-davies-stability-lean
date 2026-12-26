import SuscOp

/-! # Block susceptibility and magnetization in the periodic zero-field law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def partialMag (A : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) :=
  ∑ i ∈ A, spinSign (x i)

def second (A : Finset (TorusSite d L)) :=
  ∑ x, gibbsProb J 0 β x * partialMag A x ^ 2

def absolute (A : Finset (TorusSite d L)) :=
  ∑ x, gibbsProb J 0 β x * |partialMag A x|

def corr (i k : TorusSite d L) :=
  ∑ x, gibbsProb J 0 β x * (spinSign (x i) * spinSign (x k))

theorem second_eq (A : Finset (TorusSite d L)) :
    second J β A = ∑ i ∈ A, ∑ k ∈ A, corr J β i k := by
  simp only [second,partialMag,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm (spinSign (x k))]

theorem square_le (A : Finset (TorusSite d L)) :
    absolute J β A ^ 2 ≤ second J β A := by
  let c := absolute J β A
  have hh : 0 ≤ ∑ x, (gibbsProb J 0 β x * partialMag A x ^ 2 -
      2*c * (gibbsProb J 0 β x * |partialMag A x|) + c^2 * gibbsProb J 0 β x) := by
    apply Finset.sum_nonneg
    intro x _
    have hn := mul_nonneg (gibbsProb_pos J 0 β x).le (sq_nonneg (|partialMag A x| - c))
    rw [sub_sq,sq_abs] at hn
    linarith
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    gibbsProb_sum] at hh
  change 0 ≤ second J β A - 2*c*c + c^2*1 at hh
  change c^2 ≤ _
  linarith

theorem partial_mean (A : Finset (TorusSite d L)) :
    ∑ x, gibbsProb J 0 β x * partialMag A x = 0 := by
  have h := Equiv.sum_comp (invert d L) (fun x => gibbsProb J 0 β x * partialMag A x)
  simp only [partialMag,invert_sign,invert_gibbs,mul_neg,Finset.sum_neg_distrib] at h ⊢
  linarith

theorem partial_jump (A : Finset (TorusSite d L)) (i : TorusSite d L)
    (x : Spin (TorusSite d L)) :
    (partialMag A (fullFlip i x) - partialMag A x)^2 = if i ∈ A then 4 else 0 := by
  rw [partialMag,partialMag,← Finset.sum_sub_distrib]
  have hz (k) (hk : k ≠ i) : spinSign (fullFlip i x k) - spinSign (x k) = 0 :=
    sub_eq_zero.mpr (congrArg spinSign (Function.update_of_ne hk _ _))
  split
  next hi =>
    rw [Finset.sum_eq_single_of_mem i hi (fun k _ hk => hz k hk)]
    change (spinSign (Function.update x i (!(x i)) i) - spinSign (x i))^2 = _
    rw [Function.update_self]
    cases x i <;> norm_num [spinSign]
  next hi =>
    rw [Finset.sum_eq_zero fun k hk => hz k (fun he => hi (he ▸ hk))]
    norm_num

include hl

theorem flip_mass (i : TorusSite d L) : (∑ x, edge J β i x * 4 / 2) ≤ 1 := by
  have h : (∑ x, edge J β i x * 4 / 2) +
      (∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ x, (gibbsProb J 0 β x + 2 * (edge J β i x * tilt J β i x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [edge,tilt]
        ring
      _ = 1 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,edge_tilt hl,gibbsProb_sum]; ring
  have hn : 0 ≤ ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (gibbsProb_pos _ _ _ _).le (sq_nonneg _)
  exact (le_add_of_nonneg_right hn).trans_eq h

theorem block_bound (A : Finset (TorusSite d L)) :
    mswSpectralGap d L (β*J) * second J β A ≤ A.card := by
  apply le_trans (poincare hl J β (partialMag A) (partial_mean J β A))
  rw [energy]
  calc
    _ ≤ ∑ i : TorusSite d L, if i ∈ A then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ A
      · simp only [partial_jump,hi,ite_true]
        exact flip_mass hl J β i
      · simp [partial_jump,hi]
    _ = A.card := by simp

end Susc
end
end IsingStability.Stopped


