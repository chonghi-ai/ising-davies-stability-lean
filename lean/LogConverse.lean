import UpgradeDistance

/-!
# Explicit logarithmic mixing and the converse

An exponential envelope gives a time bound at every positive accuracy.
For the converse, use the empty perturbation family at zero amplitude.
Uniqueness identifies the stationary state with the normalized Gibbs law.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem exponential_stop (B c δ : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hδ : 0 < δ)
    (t : ℝ) (ht : Real.log (B/δ) / c ≤ t) : B * Real.exp (-c*t) ≤ δ := by
  rcases hB.eq_or_lt with he | hp
  · rw [← he, zero_mul]
    exact hδ.le
  have hlog := (div_le_iff₀' hc).mp ht
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  refine (div_le_iff₀' (Real.exp_pos _)).mpr ((div_le_iff₀ hδ).mp ?_)
  exact (Real.exp_log (div_pos hp hδ)).symm.le.trans (Real.exp_le_exp.mpr hlog)

theorem exp_mixing_time_bound {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (D : EndBlock U) (hD : IsGKLS D) (B c : ℝ) (hB : 0 ≤ B) (hc : 0 < c)
    (hm : ExponentialMixing D B c) (σ : Block U) (hσ : StationaryState D σ)
    (δ : ℝ) (hδ : 0 < δ) :
    mixingTime D σ δ ≤ max 0 (Real.log (B/δ) / c) := by
  obtain ⟨τ,_,hu,hb⟩ := hm
  rw [← hu σ hσ] at hb
  let t := max 0 (Real.log (B/δ) / c)
  have ht : 0 ≤ t := le_max_left _ _
  exact (mixingTime_bounds D σ δ t ht ((mixingDistance_le_iff D hD σ hσ δ t ht).mp
    ((hb t ht).trans (exponential_stop B c δ hB hc hδ t (le_max_right _ _))))).2

variable {d L : ℕ}

theorem perturbed_mixing_time (J h β κ H ε c : ℝ)
    (hk : 0 ≤ κ) (he : 0 ≤ ε) (hc : 0 < c) (hs : SizeEstimate d L J h β κ H ε c)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hK : ∀ a, IsGKLS (K a)) (hload : WeightBound P (perturbWeight P K) H) :
    let D := familyGen J h β κ ε P K Finset.univ
    ∃ σ, StationaryState D σ ∧ (∀ ρ, StationaryState D ρ → ρ = σ) ∧
      ∀ δ : ℝ, 0 < δ →
        mixingTime D σ δ ≤ max 0 (Real.log (8 * ((L^d : ℕ) : ℝ) / δ) / c) := by
  intro D
  have hm : ExponentialMixing D (8 * ((L^d : ℕ) : ℝ)) c := hs A P K hK hload
  have hD : IsGKLS D := familyGen_gkls J h β κ ε P K _ hk he hK
  obtain ⟨σ,hσ,hu,hb⟩ := hm
  exact ⟨σ,hσ,hu,exp_mixing_time_bound D hD _ c (by positivity) hc ⟨σ,hσ,hu,hb⟩ σ hσ⟩

theorem empty_family_mixing (J h β κ H c : ℝ) (hH : 0 ≤ H)
    (hs : SizeEstimate d L J h β κ H 0 c) :
    ExponentialMixing (referenceGen d L J h β κ) (8 * ((L^d : ℕ) : ℝ)) c := by
  let P : Empty → TorusSite d L → Prop := fun _ _ => False
  let K : ∀ a, EndBlock (Spin {x // P a x}) := fun a => a.elim
  have hload : WeightBound P (perturbWeight P K) H := by
    intro j
    simpa [siteLoad] using hH
  simpa only [familyGen, zero_smul, add_zero, referenceGen] using
    (hs Empty P K (fun a => a.elim) hload)

theorem log_time_scale (d b : ℕ) (hb : 3 ≤ b) (c : ℝ) (hc : 0 < c) :
    max 0 (Real.log (8 * ((b^d : ℕ) : ℝ) / (1/2)) / c) ≤
      polyTime d b ((Real.log 16 + 1)/c) 1 := by
  have hN : (1:ℝ) ≤ ((b^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow d b (by omega)
  have hN' := zero_lt_one.trans_le hN
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 16)
  refine max_le (polyTime_pos d b _ 1 hb (by positivity)).le ?_
  unfold polyTime
  rw [Real.rpow_one, show 8 * ((b^d : ℕ) : ℝ) / (1/2) = 16 * ((b^d : ℕ) : ℝ) by ring,
    Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hN'.ne', Real.log_mul (Real.exp_pos _).ne' hN'.ne',
    Real.log_exp, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  linarith only [mul_nonneg hl.le (Real.log_nonneg hN)]

theorem log_time_of_stability (J h β κ H : ℝ) (hk : 0 ≤ κ) (hH : 0 < H)
    (hs : UniformStability d J h β κ H) :
    ∃ a : ℝ, 0 < a ∧ ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a 1 := by
  obtain ⟨ε₀,c,hε,hc,hu⟩ := hs
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 16)
  refine ⟨(Real.log 16 + 1)/c,by positivity,?_⟩
  intro b hb
  have hm := empty_family_mixing J h β κ H c hH.le (hu b hb 0 le_rfl hε.le)
  exact (exp_mixing_time_bound _ (zero_gen_gkls J h β κ hk) _ c (by positivity) hc hm
    _ (gibbs_stationary hb J h β κ hk) (1/2) (by norm_num)).trans (log_time_scale d b hb c hc)

end
end IsingStability.Stopped
