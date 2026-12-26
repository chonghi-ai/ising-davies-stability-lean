import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Weighted four-cycle for the algebraic equal-field count -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- Codes 0,1,2 represent signed edge labels -1,0,1.
The factor k counts assignments on a zero side excluding corners. -/
def ballPairWeight (k : ℕ) (i j : Fin 3) : ℕ :=
  if i = j ∧ i ≠ 1 then 0
  else (if i = 1 then k else 1) * (if i.val + j.val = 2 then 2 else 1)

def ballPairMatrix (k : ℕ) : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of (ballPairWeight k)

/-- Complete weighted cycle, before removing the diagonal and forgetting order. -/
def ballPairCycle (k : ℕ) : ℕ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
    ballPairWeight k a b * ballPairWeight k b c *
    ballPairWeight k c d * ballPairWeight k d a

theorem ballPair_cycle_trace (k : ℕ) :
    ballPairCycle k = Matrix.trace (ballPairMatrix k ^ 4) := by
  rw [ballPairCycle,Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply,show (4:ℕ) = 1+(1+(1+1)) from rfl,
    pow_add,pow_add,pow_add,pow_one]
  simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc,ballPairMatrix,Matrix.of_apply]

set_option maxHeartbeats 500000 in
theorem ballPair_trace (k : ℕ) :
    Matrix.trace (ballPairMatrix k ^ 4) =
      (2*k)^4 + 2*(2*(2*k)^3 + 5*(2*k)^2 + 8*(2*k) + 16) := by
  rw [show (4:ℕ) = 2+2 from rfl,pow_add,pow_two]
  norm_num [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    ballPairMatrix,ballPairWeight]
  ring

/-- The reduction from geometric boundary labels to this cycle is separate.
This theorem counts the unordered, distinct contribution of the model. -/
theorem ballPair_cycle_formula (R : ℕ) (hR : 2 ≤ R) :
    (ballPairCycle (2^(R-1)) - 2^(4*R)) / 2 =
      2*(2^R)^3 + 5*(2^R)^2 + 8*2^R + 16 := by
  have h : 2*2^(R-1) = (2:ℕ)^R := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ R by omega)]
  rw [ballPair_cycle_trace,ballPair_trace,h, Nat.mul_comm 4, pow_mul,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

theorem ballPair_cycle_v20 (R : ℕ) (hR : 2 ≤ R) :
    (ballPairCycle (2^(R-1)) - 2^(4*R)) / 2 =
      4*(2^(3*R-1) + 2^(2*R) + 2^(2*R-2) + 2^(R+1))+16 := by
  rw [ballPair_cycle_formula R hR]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [show 3*(2+k)-1 = k*3+5 by omega,show 2*(2+k)-2 = k*2+2 by omega,
    show 2*(2+k) = k*2+4 by omega,show 2+k+1 = k+3 by omega, Nat.add_comm 2 k]
  simp only [pow_add, pow_mul]
  ring

theorem ballPair_singleton_formula :
    (∑ j ∈ Finset.range 5, Nat.choose (Nat.choose 4 j) 2) = 27 := by
  decide

end
end IsingStability.Stopped
