import ProjectClockAtom

/-! # Exact projection of the time-t ordered, binned clock law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem clockClip_mass {A B : Type} [Fintype A] [Fintype B]
    (s : Finset ℝ) (e : A ↪ B) (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (t : ℝ) (a : ClockRecord A s) :
    HasSum (fun n : ℕ => orderedClockMass B t n *
      clockSlice s n (recordAtom s a ∘ clockClip s e))
      (orderedClockMass A t a.1 * cellProduct s a.2.2) := by
  rcases a with ⟨k,u,m⟩
  simp only [clockSlice_atom s e hs h1]
  apply (hasSum_nat_add_iff' k).mp
  have hz : ∑ n ∈ Finset.range k, orderedClockMass B t n *
      ((n.choose k:ℝ) * clockOmitted A B ^ (n-k) * cellProduct s m) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul,zero_mul,mul_zero]
  rw [hz, sub_zero]
  have h := (poisson_weight_sum (clockOmitted A B * t)).mul_right
    (orderedClockMass A t k * cellProduct s m)
  rw [one_mul] at h
  apply h.congr_fun
  intro n
  have he : ((n+k).choose k:ℝ) * n.factorial * k.factorial = (n+k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  have hh : Real.exp (-(Fintype.card B*t)) =
      Real.exp (-(clockOmitted A B*t))*Real.exp (-(Fintype.card A*t)) := by
    rw [← Real.exp_add]
    unfold clockOmitted
    ring_nf
  unfold orderedClockMass poissonWeight
  rw [Nat.add_sub_cancel,hh,pow_add,mul_pow]
  field_simp
  rw [← he]
  ring

end
end IsingStability.Stopped

