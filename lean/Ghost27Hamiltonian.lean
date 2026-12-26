import Ghost27Full
import Ghost27Entries

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

theorem boundary_entry (i : ↥(cube d N)) (j : Fin d) :
    (∑ a : Bool, if phaseMove i.val (j,a) ∈ cube d N then (0:ℝ) else spinSign true) =
      (if (embed d N i j).val + 1 < 2*N+1 then 0 else spinSign true) +
      (if (embed d N i j).val = 0 then spinSign true else 0) := by
  rw [Fintype.sum_bool]
  simp only [step_tests,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> first | rfl | omega

theorem rooted_log (J β : ℝ) (x : Spin (slabBox d N)) :
    logWt p0 q0 (β*J) (H d N) (rooted x) = -β * slabBoxHamiltonian J true x := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [full_double,Fintype.sum_prod_type,slabBoxHamiltonian]
  rw [show ∀ y : ℝ, 2 * (-β * (-y / 2)) = β * y from fun y => by ring,Finset.mul_sum]
  refine Fintype.sum_equiv (embed d N) _ _ fun i => ?_
  rw [Fintype.sum_prod_type,slabBoxField,slabBoxExternal,← mul_add,← Finset.sum_add_distrib]
  simp only [rooted_entry]
  simp only [p0,rooted,← Finset.mul_sum]
  simp only [Finset.sum_add_distrib,boundary_entry]
  ring

end Susc.Free.SL
end
end IsingStability.Stopped
