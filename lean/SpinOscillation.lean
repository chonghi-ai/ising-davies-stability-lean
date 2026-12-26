import TotalSpin

/-!
# Oscillation of a bounded test

If the extremal configurations are equal after a common word, every
initial state gives that same output. Otherwise the total spin gap is
at least two. This also covers an empty set of active sites.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem netSpin_test (f : Spin V → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (x y : Spin V) (R : Spin V → Spin V) (hm : Monotone R) :
    f (R x) - f (R y) ≤ netSpin V (R (fun _ => true)) - netSpin V (R (fun _ => false)) := by
  let hi : Spin V := fun _ => true
  let lo : Spin V := fun _ => false
  have hl (a : Spin V) : R lo ≤ R a := hm (fun _ => Bool.false_le _)
  have hu (a : Spin V) : R a ≤ R hi := hm (fun _ => Bool.le_true _)
  by_cases hh : R hi = R lo
  · have he (a : Spin V) : R a = R lo := le_antisymm ((hu a).trans_eq hh) (hl a)
    rw [he x, he y, he (fun _ => true), sub_self, sub_self]
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hh
  have hone : (1:ℝ) ≤ ∑ j, (if R hi j ≠ R lo j then (1:ℝ) else 0) := by
    have hle := Finset.single_le_sum (f := fun j => if R hi j ≠ R lo j then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
    simpa only [ite_eq_left hi'] using hle
  rw [netSpin_diff (hl hi)]
  change _ ≤ 2 * ∑ j, (if R hi j ≠ R lo j then (1:ℝ) else 0)
  linarith only [hone, (abs_le.mp (hf (R x))).2, (abs_le.mp (hf (R y))).1]

theorem heat_test_oscillation (p : V → Spin V → ℝ) (θ : ℝ)
    (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, Monotone (p i))
    (hi : TotalInfluence p θ) (t : ℝ) (ht : 0 ≤ t)
    (f : Spin V → ℝ) (hf : ∀ x, |f x| ≤ 1) (x y : Spin V) :
    evolveAt (heatQ p) t f x - evolveAt (heatQ p) t f y ≤
      2 * ((Fintype.card V : ℝ) * Real.exp (-(1-θ)*t)) := by
  refine (heat_compare_tests p hp hm t ht f (netSpin V) x y _ _ (netSpin_test f hf x y)).trans ?_
  have hh := netSpin_decay p θ hp hm hi t ht
  change (evolveAt (heatQ p) t (netSpin V) (fun _ => true) -
    evolveAt (heatQ p) t (netSpin V) (fun _ => false)) / 2 ≤ _ at hh
  rw [mul_comm (2:ℝ)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hh

end
end IsingStability.Stopped

