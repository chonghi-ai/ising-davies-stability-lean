import EntropyDensity

/-! # Entropy dissipation for the actual frozen semigroup

The only functional-inequality premise uses the unweighted flips.
All time differentiation is at positive times.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem frozenDirichlet_log (f : Spin ↥I → ℝ) (hf : ∀ y, 0 < f y) :
    4 * frozenDirichlet J h β I τ (fun y => Real.sqrt (f y)) (fun y => Real.sqrt (f y)) ≤
      frozenDirichlet J h β I τ f (fun y => Real.log (f y)) := by
  unfold frozenDirichlet
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (4:ℝ),← sq]
  exact mul_le_mul_of_nonneg_left (entropy_sqrt_bound (hf _) (hf _))
    (mul_nonneg (frozenGibbs_nonneg _ _ _ _ _ _) (isingRate_pos _ _).le)

theorem frozenEntropy_dissipation (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (γ : ℝ) (hls : FrozenLSI J h β I τ γ) (x : Spin ↥I) (t : ℝ) (ht : 0 < t) :
    let f := frozenDensity J h β I τ x t
    2 * (rateFloor d J h β * γ) * frozenEntropy J h β I τ x t ≤
      frozenDirichlet J h β I τ f (fun y => Real.log (f y)) := by
  intro f
  let g := fun y => Real.sqrt (f y)
  have hp (y) : 0 < f y := frozenDensity_pos J h β I τ hl x t ht y
  have hs (y) : g y ^ 2 = f y := Real.sq_sqrt (hp y).le
  have hn : (∑ y, frozenGibbs J h β I τ y * g y^2) = 1 := by
    simp only [hs]
    exact frozenDensity_mass J h β I τ x t ht.le
  have hls' := hls g hn
  rw [show (fun y => g y ^ 2) = f from funext hs] at hls'
  refine le_trans ?_ (frozenDirichlet_log J h β I τ f hp)
  change 2 * (rateFloor d J h β * γ) * frozenEnt J h β I τ f ≤
    4 * frozenDirichlet J h β I τ g g
  linarith only [mul_le_mul_of_nonneg_left hls' (rateFloor_pos d J h β).le,
    flatFlipForm_compare J h β I τ hl hJ hb g]

theorem entropy_integrating_factor (F : ℝ → ℝ) (α : ℝ) (hc : Continuous F)
    (hd : ∀ t : ℝ, 0 < t → ∃ z, α * F t ≤ z ∧ HasDerivAt F (-z) t)
    (t : ℝ) (ht : 0 ≤ t) : F t ≤ F 0 * Real.exp (-α*t) := by
  let g (s : ℝ) := F 0 - Real.exp (α*s) * F s
  have hcont : Continuous g :=
    continuous_const.sub ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hc)
  have hg : 0 ≤ g t := by
    refine entropy_rising t ht g (by simp [g]) hcont.continuousOn ?_
    intro s hs _
    obtain ⟨z,hz,hder⟩ := hd s hs
    have he : HasDerivAt (fun u => Real.exp (α * u)) (α * Real.exp (α*s)) s := by
      simpa only [Real.exp_eq_exp_ℝ,smul_eq_mul,mul_comm] using hasDerivAt_exp_smul_const α s
    refine ⟨_,?_,(he.fun_mul hder).const_sub (F 0)⟩
    linarith only [mul_le_mul_of_nonneg_left hz (Real.exp_pos (α*s)).le]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact sub_nonneg.mp hg

theorem frozenEntropy_decay (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (γ : ℝ) (hls : FrozenLSI J h β I τ γ) (x : Spin ↥I) (t : ℝ) (ht : 0 ≤ t) :
    frozenEntropy J h β I τ x t ≤ Real.log (1 / frozenGibbs J h β I τ x) *
      Real.exp (-(2 * (rateFloor d J h β * γ))*t) := by
  rw [← frozenEntropy_zero]
  refine entropy_integrating_factor _ _ (frozenEntropy_cont J h β I τ hl x) ?_ t ht
  intro s hs
  exact ⟨_,frozenEntropy_dissipation J h β I τ hl hJ hb γ hls x s hs,
    frozenEntropy_deriv J h β I τ hl x s hs⟩

end
end IsingStability.Stopped
