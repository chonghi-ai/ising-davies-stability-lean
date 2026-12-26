import Sweep28Pair
import PauliTwirl

/-! # Orthogonal heat-bath projections and the Dirichlet form -/
set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section
variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def Q (i : TorusSite d L) (f : Obs d L) : Obs d L := f - P J β i f

theorem P_add (i : TorusSite d L) (f g : Obs d L) :
    P J β i (f+g) = P J β i f + P J β i g := by
  funext x
  simp only [P, Pi.add_apply]
  ring

theorem P_sub (i : TorusSite d L) (f g : Obs d L) :
    P J β i (f-g) = P J β i f - P J β i g := by
  funext x
  simp only [P, Pi.sub_apply]
  ring

theorem P_smul (i : TorusSite d L) (a : ℝ) (f : Obs d L) :
    P J β i (a • f) = a • P J β i f := by
  funext x
  simp only [P, Pi.smul_apply, smul_eq_mul]
  ring

theorem P_one (i : TorusSite d L) : P J β i 1 = 1 := by
  funext x
  simp [P]

theorem Q_sub (i : TorusSite d L) (f g : Obs d L) :
    Q J β i (f-g) = Q J β i f - Q J β i g := by
  rw [Q, P_sub, Q, Q]
  abel

theorem outside_loss (i j : TorusSite d L) (hj : j ∉ closedNbr i) (x : Spin (TorusSite d L)) :
    torusLoss J 0 i (fullFlip j x) = torusLoss J 0 i x := by
  refine torusLoss_local J 0 i _ _ fun k hk => ?_
  exact Function.update_of_ne (show k ≠ j from fun he => hj (he ▸ hk)) _ _

theorem P_comm (i j : TorusSite d L) (hj : j ∉ torusNbr i) (f : Obs d L) :
    P J β i (P J β j f) = P J β j (P J β i f) := by
  by_cases he : i = j
  · rw [he]
  have h1 : j ∉ closedNbr i := by simp [closedNbr, Ne.symm he, hj]
  have h2 : i ∉ closedNbr j := by simp [closedNbr, he, torusNbr_symm j i, hj]
  funext x
  simp only [P, outside_loss J i j h1, outside_loss J j i h2, fullFlip_comm i j]
  ring

include hl

theorem P_flip (i : TorusSite d L) (f : Obs d L) (x : Spin (TorusSite d L)) :
    P J β i f (fullFlip i x) = P J β i f x := by
  have ha : torusLoss J 0 i (fullFlip i x) = -torusLoss J 0 i x := by
    rw [torusLoss_eq_energy_diff hl, torusLoss_eq_energy_diff hl, fullFlip_involutive]
    ring
  simp only [P, ha, isingRate_neg]
  rw [fullFlip_involutive]
  ring

theorem P_idem (i : TorusSite d L) (f : Obs d L) :
    P J β i (P J β i f) = P J β i f := by
  funext x
  rw [P, P_flip hl, sub_self, mul_zero, add_zero]

theorem P_symm (i : TorusSite d L) (f g : Obs d L) :
    ip J β (P J β i f) g = ip J β f (P J β i g) := by
  let A (x : Spin (TorusSite d L)) := edge J β i x * f x * g (fullFlip i x)
  apply sub_eq_zero.mp
  rw [ip, ip, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ x, (A (fullFlip i x) - A x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold A
      rw [edge_flip hl, fullFlip_involutive]
      unfold edge P
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

theorem P_centered {J β : ℝ} (i : TorusSite d L) {f : Obs d L} (hf : Centered J β f) :
    Centered J β (P J β i f) := by
  have h := P_symm hl J β i f 1
  rw [P_one] at h
  simp only [ip, Pi.one_apply, mul_one] at h
  exact h.trans hf

theorem P_diag (i : TorusSite d L) (f : Obs d L) :
    ip J β (P J β i f) (P J β i f) = ip J β f (P J β i f) := by
  rw [P_symm hl, P_idem hl]

theorem Q_diag (i : TorusSite d L) (f : Obs d L) :
    ip J β (Q J β i f) (Q J β i f) = ip J β f (Q J β i f) := by
  rw [Q, ip_left_sub, ip_right_sub J β (P J β i f), P_diag hl, P_symm hl, sub_self, sub_zero]

theorem loss (i : TorusSite d L) (f : Obs d L) :
    len J β (Q J β i f)^2 + len J β (P J β i f)^2 = len J β f ^ 2 := by
  rw [len_sq, len_sq, len_sq, P_diag hl, Q_diag hl, Q, ip_right_sub, sub_add_cancel]

theorem P_short (i : TorusSite d L) (f : Obs d L) :
    len J β (P J β i f) ≤ len J β f :=
  le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (loss hl J β i f))
    (len_nonneg _ _ _)

theorem Q_short (i : TorusSite d L) (f : Obs d L) :
    len J β (Q J β i f) ≤ len J β f :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (loss hl J β i f))
    (len_nonneg _ _ _)

theorem Q_P_self (i : TorusSite d L) (f : Obs d L) :
    len J β (Q J β i (P J β i f)) = 0 := by
  rw [Q, P_idem hl, sub_self, len, ip_zero_left, Real.sqrt_zero]

theorem Q_P_bound (i j : TorusSite d L) (f : Obs d L) :
    len J β (Q J β i (P J β j f)) ≤
      len J β (Q J β i f) + if j ∈ torusNbr i then len J β (Q J β j f) else 0 := by
  split
  next =>
    have he : Q J β i (P J β j f) = Q J β i f - Q J β i (Q J β j f) := by
      rw [← Q_sub, show f - Q J β j f = P J β j f from sub_sub_cancel _ _]
    rw [he]
    exact (len_sub _ _ _ _).trans (add_le_add_right (Q_short hl J β i (Q J β j f)) _)
  next hj =>
    rw [add_zero, Q, P_comm J β i j hj, ← P_sub]
    exact P_short hl J β j (Q J β i f)

theorem energy_residual (f : Obs d L) :
    energy J β f = ∑ i, len J β (Q J β i f)^2 := by
  simp only [len_sq, Q_diag hl]
  simp only [ip, energy_eq hl, torus_heatQ_apply, ← Finset.sum_neg_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Q, P, Pi.sub_apply]
  ring

end
end IsingStability.Stopped.Susc.Rate
