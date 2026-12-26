import SpeedMass

/-!
# Path contributions in the finite-size criterion

The improved live bound in Lemma 4.1 removes one copy of the outer
path term. Keeping the two volumes separate also gives a bound before
enlarging the inner ball.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable (d R : ℕ) (m T V W u : ℝ)

/-- A half-radius tail with prefactor `C` bounds the two path terms. -/
theorem path_contribution_scaled (C : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (htail : speedTheta d (halfLayer R) T ≤ C * Real.exp (-(m+1)*T)) :
    W * (u + speedTheta d (halfLayer R) T) +
      V * Real.exp (m*T) * speedTheta d (R-1) T ≤
      W*u + C*(W+V)*Real.exp (-T) := by
  have hle := speedTheta_antitone d T hT (show halfLayer R ≤ R-1 by unfold halfLayer; omega)
  have he : Real.exp (-(m+1)*T) ≤ Real.exp (-T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hm hT])
  have ha : Real.exp (m*T) * Real.exp (-(m+1)*T) = Real.exp (-T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ W * (u + C * Real.exp (-T)) +
          V * Real.exp (m*T) * (C * Real.exp (-(m+1)*T)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (htail.trans (mul_le_mul_of_nonneg_left he hC))) hW)
        (mul_le_mul_of_nonneg_left (hle.trans htail) (by positivity))
    _ = W * (u + C * Real.exp (-T)) +
          V*C * (Real.exp (m*T) * Real.exp (-(m+1)*T)) := by ring
    _ = _ := by rw [ha]; ring

theorem path_contribution_sharp (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hW : 0 ≤ W)
    (htail : speedTheta d (halfLayer R) T ≤ 2 * Real.exp (-(m+1)*T)) :
    W * (u + speedTheta d (halfLayer R) T) +
      V * Real.exp (m*T) * speedTheta d (R-1) T ≤
      W*u + 2*(W+V)*Real.exp (-T) :=
  path_contribution_scaled d R m T V W u 2 hm hT hV hW (by norm_num) htail

/-- Reuse the manuscript's tail estimate, with a coefficient of four. -/
theorem path_contribution_four (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hWV : W ≤ V)
    (htail : speedTheta d (halfLayer R) T ≤ 2 * Real.exp (-(m+1)*T)) :
    W * (u + speedTheta d (halfLayer R) T) +
      V * Real.exp (m*T) * speedTheta d (R-1) T ≤
      W*u + 4*V*Real.exp (-T) := by
  refine (path_contribution_sharp d R m T V W u hm hT hV hW htail).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end
end IsingStability.Stopped
