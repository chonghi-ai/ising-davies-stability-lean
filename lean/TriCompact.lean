import TriObstruction

/-! # Compact trace duality turns nonattainment into a uniform strict gap -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {V W : Type} [Fintype V] [DecidableEq V]

theorem strict_dual (D : EndBlock V) (B : ℝ)
    (hs : ∀ M H, matrixTrace V (D M * H) = matrixTrace V (M * D H))
    (hn : ∀ H : Block V, ‖H‖ ≤ 1 → ‖D H‖ < B) :
    ∃ C : ℝ, 0 ≤ C ∧ C < B ∧ ∀ M : Block V, traceNorm (D M) ≤ C * traceNorm M := by
  have hc := isCompact_closedBall (0 : Block V) 1
  have h0 : (0 : Block V) ∈ Metric.closedBall 0 1 := by simp
  obtain ⟨A,hA,hmax⟩ := hc.exists_isMaxOn ⟨0,h0⟩ D.continuous_of_finiteDimensional.norm.continuousOn
  rw [Metric.mem_closedBall,dist_zero_right] at hA
  refine ⟨‖D A‖,norm_nonneg _,hn A hA,fun M => ?_⟩
  apply traceNorm_le
  intro H hH
  rw [hs]
  have h : ‖D H‖ ≤ ‖D A‖ := hmax (show H ∈ Metric.closedBall (0 : Block V) 1 by
    rwa [Metric.mem_closedBall,dist_zero_right])
  exact (traceNorm_test_opNorm M (D H)).trans (mul_le_mul_of_nonneg_right h (traceNorm_nonneg _))

variable [DecidableEq W] (p : V → W) (s : Finset W) (f : V ≃ V)

theorem strict_trace (hp : ∀ x, p x ∈ s) (hf : Function.Involutive f)
    (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (x : V) (hx : ∀ i, p i = p x → i = x) (hn : p (f x) ≠ p x)
    (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-a*(s.card : ℝ)⁻¹)
    (hr : 0 < r) (D : EndBlock V) (he : ∀ M, D M = r • delta p s f a b M) :
    ∃ C : ℝ, 0 ≤ C ∧ C < r * cap s a b ∧ ∀ M : Block V, traceNorm (D M) ≤ C * traceNorm M := by
  apply strict_dual
  · intro M H
    rw [he,he,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,delta_pair p s f hf hl]
  intro H hH
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_lt_mul_of_pos_left (strict_norm p s f hp hf hl x hx hn a b ha hb hc H hH) hr

variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)

abbrev errorMap (t : ℝ) :=
  flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i

theorem delta_site (t : ℝ) (M : Block (Spin (TorusSite d L))) :
    let r := Real.exp (-t/2)
    errorMap J h i t M = r • delta (zeroBathLabel J h i) (zeroBathLabels J h i) (fullFlip i)
      (1-r/2) (r/2) M := by
  have h1 : zeroBathRemainder (zeroBathLabel J h i) (zeroBathLabels J h i) M =
      zeroBathPinch J h i M - ((zeroBathLabels J h i).card:ℝ)⁻¹ • M := by
    ext x y
    rw [Matrix.sub_apply,Matrix.smul_apply,zeroBathPinch_apply,
      zeroBathRemainder_apply,zeroBathWeight,sub_smul]
    simp only [ite_smul,one_smul,zero_smul]
  have h2 : turn (zeroBathLabel J h i) (fullFlip i) M = zeroBathFlip J h i M := by
    ext x y
    exact (zeroBathFlip_apply J h i M x y).symm
  dsimp only [errorMap,LinearMap.sub_apply,flowLinear_apply]
  rw [zeroBath_flow_error,delta,h1,h2]
  module

end Triangle
end
end IsingStability.Stopped
