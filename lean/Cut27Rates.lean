import Cut27Necessity
import Plus27Time

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d L : ℕ} {J β βc κ : ℝ}

def Wcrit (d : ℕ) (J : ℝ) := (d:ℝ)*Real.tanh ((criticalBeta d J).toReal * J)

theorem strong_charged (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc) :
    Charged d (βc*J) ((d:ℝ)*Real.tanh (βc*J)) := by
  refine charged_glb hJ hc (fun b => (d:ℝ) * Real.tanh (b*J)) ?_
    (fun _ hb => cut_strong hJ hb d)
  simp only [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  have hu : Continuous (fun b : ℝ => b * J) := continuous_id.mul continuous_const
  have h₁ := Real.continuous_exp.comp hu
  have h₂ := Real.continuous_exp.comp hu.neg
  exact continuous_const.mul (((h₁.sub h₂).div_const 2).div ((h₁.add h₂).div_const 2)
    (fun b => ne_of_gt (div_pos (add_pos (Real.exp_pos (b*J)) (Real.exp_pos (-(b*J))))
      (show (0:ℝ) < 2 from zero_lt_two))))

theorem strong_actual (hJ : 0 ≤ J) (hb : 0 ≤ β) (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    Charged d ((criticalBeta d J).toReal*J) (Wcrit d J) :=
  strong_charged hJ (excluded_glb hb he).1

theorem Wcrit_bounds (hJ : 0 ≤ J) (he : criticalBeta d J ≠ ⊤) :
    0 < Wcrit d J ∧ Wcrit d J < (d:ℝ) := by
  have hp : 0 < Wcrit d J := charged_pos (mul_nonneg ENNReal.toReal_nonneg hJ)
    (strong_charged hJ (criticalBeta_glb he))
  have hd : 0 < (d:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) fun heq => by
    unfold Wcrit at hp
    rw [← heq,zero_mul] at hp
    exact lt_irrefl _ hp
  exact ⟨hp,mul_lt_of_lt_one_right hd (Real.tanh_lt_one _)⟩

theorem spectral (hJ : 0 ≤ J) (hb : 0 ≤ β) (he : criticalBeta d J ≤ ENNReal.ofReal β)
    (hl : 3 ≤ L) : mswSpectralGap d L (β*J) ≤ (timeFactor L (Wcrit d J))⁻¹ :=
  charged_gap (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ) (strong_actual hJ hb he) hl

theorem slow (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hl : 3 ≤ L) :
    Real.log 2 * timeFactor L (Wcrit d J) ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  charged_time hJ hb hk (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ) (strong_actual hJ hb he) hl

theorem slow_error (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hl : 3 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    Real.log (1/δ) * timeFactor L (Wcrit d J) ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ :=
  charged_mixing hJ hb hk (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ) (strong_actual hJ hb he) hl hδ

end
end IsingStability.Stopped.Susc.Free.SL
