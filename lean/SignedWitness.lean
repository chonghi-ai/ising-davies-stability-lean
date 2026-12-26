import SignedSite
import HeatDistance

/-! # A diagonal point input and a matching binary observable -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


variable {V : Type} [DecidableEq V] [Fintype V]
  (f : V ≃ V) (s : V → Bool) (ω : V → ℝ) (r : ℝ → ℝ)
  (hf : Function.Involutive f) (hs : ∀ i, s (f i) = !s i)

def pointInput (i : V) : Block V := Matrix.single i i (1:ℂ)

theorem pointInput_state (i : V) : IsState (pointInput i) := heat_point_state i

theorem pointInput_norm (i : V) : traceNorm (pointInput i) = 1 :=
  traceNorm_state _ (pointInput_state i)

theorem signedSite_pauliZ : ‖pauliZ s‖ ≤ 1 := by
  rw [pauliZ, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  cases s i <;> simp

include hf hs

omit hs in
theorem signedSite_point (i : V) :
    siteOp f s ω r 0 (pointInput i) = r (ω i) • (pointInput (f i) - pointInput i) := by
  ext u v
  rw [siteOp_apply,Matrix.smul_apply,Matrix.sub_apply,smul_sub,mul_zero,ite_self,zero_smul,sub_zero]
  congr 1
  · by_cases h : u = f i ∧ v = f i
    · obtain ⟨hu,hv⟩ := h
      subst u v
      simp [hf i,pointInput]
    have e : pointInput i (f u) (f v) = 0 := by
      simp only [pointInput,Matrix.single_apply]
      split
      · have ha := hf u
        have hb := hf v
        grind
      rfl
    have e' : pointInput (f i) u v = 0 := by
      simp only [pointInput,Matrix.single_apply]
      split <;> grind
    simp [e,e']
  · by_cases h : u = i ∧ v = i
    · obtain ⟨hu,hv⟩ := h
      subst u v
      rw [add_self_div_two]
    have e : pointInput i u v = 0 := by
      simp only [pointInput,Matrix.single_apply]
      split <;> grind
    simp [e]

theorem signedSite_test (i : V) :
    ‖matrixTrace V (siteOp f s ω r 0 (pointInput i) * pauliZ s)‖ = 2 * |r (ω i)| := by
  rw [signedSite_point f s ω r hf, Matrix.smul_mul, map_smul, Matrix.sub_mul, map_sub,
    pointInput, pointInput, matrixTrace_single_mul,matrixTrace_single_mul,norm_smul,Real.norm_eq_abs,
    pauliZ,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,hs]
  cases s i <;> norm_num <;> ring

theorem signedSite_attains (i : V) (b : ℝ) (hb : 0 ≤ b) (hr : ∀ j, |r (ω j)| ≤ b/2)
    (hi : |r (ω i)| = b/2) : traceNorm (siteOp f s ω r 0 (pointInput i)) = b := by
  apply le_antisymm
  · simpa only [pointInput_norm,mul_one] using signedSite_trace f s ω r hf hs b hb hr (pointInput i)
  have h := traceNorm_test (siteOp f s ω r 0 (pointInput i)) (pauliZ s) (signedSite_pauliZ s)
  rw [signedSite_test f s ω r hf hs,hi] at h
  linarith

end
end IsingStability.Stopped
