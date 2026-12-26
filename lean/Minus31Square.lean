import Sharp29Base

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {N T : ℕ} (f : ℕ → ℕ)

theorem doubled (hn : 0 < N) (hh : ∀ i < N, f (T+i) < N * (f (T+i+1) - f (T+i))) :
    2 * f T ≤ f (T+N) := by
  have he (i : ℕ) (hi : i ≤ N) : (N+i) * f T ≤ N * f (T+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < N := hi
      have hp := ih hi'.le
      have hu : f T ≤ f (T+i) := Nat.le_of_mul_le_mul_left
        ((Nat.mul_le_mul_right _ (Nat.le_add_right N i)).trans hp) hn
      have hv := hh i hi'
      rw [Nat.mul_sub] at hv
      rw [← Nat.add_assoc,add_mul,one_mul,← Nat.add_assoc]
      omega
  apply Nat.le_of_mul_le_mul_left _ hn
  simpa only [← mul_assoc,mul_two] using (he N le_rfl)

theorem square_choice (hn : 0 < N) (hi : 0 < f (3*N^2)) (hv : f (4*N^2) < 2^N) :
    ∃ t : ℕ, 3*N^2 ≤ t ∧ t < 4*N^2 ∧ N * (f (t+1)-f t) ≤ f t := by
  by_contra! hc
  have hl (j : ℕ) (hj : j ≤ N) : 2^j ≤ f (3*N^2+j*N) := by
    induction j with
    | zero => simpa using (show 1 ≤ f (3*N^2) from hi)
    | succ j ih =>
      rw [pow_succ',Nat.succ_mul j N,← Nat.add_assoc]
      apply le_trans (Nat.mul_le_mul_left 2 (ih (by omega)))
      apply doubled f hn
      intro i h
      apply hc _ (by omega)
      have h1 := Nat.mul_le_mul_right N hj
      rw [Nat.succ_mul j N,←sq] at h1
      omega
  have he := hl N le_rfl
  rw [show 3*N^2+N*N=4*N^2 by ring] at he
  exact hv.not_ge he

end
end IsingStability.Stopped.Susc.Free.SL.Minus

