import FlowBackward
import SiteNorm

/-!
# An infinitesimal contraction estimate with positive damping

For small positive r, sandwich the earlier observable g(t-r) between two
copies of I-rH. Compare it with (1+rα) P(-r)g(t). Their difference is
rE to first order. The forward map P(r) and the sandwich both contract,
so the estimate needs neither a product formula nor norm derivatives.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem damping_step_norm (a : U → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖(1 : Block U) - r • Matrix.diagonal (fun u => (a u : ℂ))‖ ≤ 1 := by
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r * a i < 1 := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun r : ℝ => r * a i) (𝓝[>] 0) (𝓝 0) := by
      have ht' : Tendsto (fun r : ℝ => r * a i) (𝓝[>] 0) (𝓝 (0 * a i)) :=
        (continuous_id'.mul continuous_const).continuousWithinAt
      simpa using ht'
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hs, eventually_mem_nhdsWithin] with r hr hr0
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Pi.smul_apply, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hr i).le)]
  exact sub_le_self _ (mul_nonneg (le_of_lt (show 0 < r from hr0)) (ha i))

theorem damped_increment_of_step (M : EndBlock U) (hM : IsGKLS M) (H : Block U)
    (hsand : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖(1 : Block U) - r • H‖ ≤ 1) (α : ℝ) (g : ℝ → Block U) (t : ℝ) (E : Block U)
    (hg : HasDerivAt (fun r => g (t-r))
      (-(observableDual M (g t) - (H * g t +
        g t * H) - α • g t + E)) 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖g t‖ - ‖g (t-r)‖ ≤ r * ((‖E‖ - α * ‖g t‖) + ε) := by
  let D (r : ℝ) := (1 : Block U) - r • H
  let P (r : ℝ) := EntryFlow.flow (observableDual M) (-r) (g t)
  have hD : HasDerivAt D (-H) 0 := by
    simpa [D] using ((hasDerivAt_id' (0:ℝ)).smul_const H).const_sub (1 : Block U)
  have hs : HasDerivAt (fun r : ℝ => 1 + r * α) α 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const α).const_add 1
  have hd : HasDerivAt (fun r => (1 + r * α) • P r - D r * g (t-r) * D r) E 0 := by
    apply ((hs.smul (entryFlow_backward_deriv (observableDual M) (g t))).sub
      ((hD.mul hg).mul hD)).congr_deriv
    simp only [D, Pi.mul_apply, neg_zero, entryFlow_at_zero, zero_mul, add_zero, one_smul,
      zero_smul, sub_zero, one_mul, mul_one, neg_mul, mul_neg]
    abel
  have he := hd.tendsto_slope_zero_right.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [he, hsand, eventually_mem_nhdsWithin] with r hr hn hr0
  have hp : 0 < r := hr0
  have hzero : (1 + 0 * α) • P 0 - D 0 * g t * D 0 = 0 := by
    simp [P, D, entryFlow_at_zero]
  simp only [zero_add, hzero, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp] at hr
  have hb := (norm_sub_norm_le _ _).trans ((inv_mul_le_iff₀ hp).mp hr.le)
  have hleft : (1+r*α) * ‖g t‖ ≤ ‖(1+r*α) • P r‖ := by
    have hc := flow_contraction M hM r hp.le (P r)
    change ‖EntryFlow.flow (observableDual M) r (EntryFlow.flow _ (-r) _)‖ ≤ ‖P r‖ at hc
    rw [← EntryFlow.add, add_neg_cancel, entryFlow_at_zero] at hc
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (le_abs_self _) hc (norm_nonneg _) (abs_nonneg _)
  have hright := norm_sandwich_of_le_one (D r) (g (t-r)) hn
  linarith only [hleft, hright, hb]

theorem damped_increment (M : EndBlock U) (hM : IsGKLS M) (a : U → ℝ)
    (ha : ∀ i, 0 ≤ a i) (α : ℝ) (g : ℝ → Block U) (t : ℝ) (E : Block U)
    (hg : HasDerivAt (fun r => g (t-r))
      (-(observableDual M (g t) - (Matrix.diagonal (fun u => (a u : ℂ)) * g t +
        g t * Matrix.diagonal (fun u => (a u : ℂ))) - α • g t + E)) 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖g t‖ - ‖g (t-r)‖ ≤ r * ((‖E‖ - α * ‖g t‖) + ε) := by
  exact damped_increment_of_step M hM _ (damping_step_norm a ha) α g t E hg ε hε

end
end IsingStability.Stopped
