import BackwardComparison

/-!
# Comparison with a differentiable scalar barrier

At a positive maximum of (f-g)/(1+t) the slope of a supporting
function exceeds g' by exactly the maximum. A left difference
inequality rules this out, even when f itself has corners.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem backward_barrier (T : ℝ) (hT : 0 ≤ T) (f g b : ℝ → ℝ)
    (hf : Continuous f) (hg : ∀ t, HasDerivAt g (b t) t) (h0 : f 0 ≤ g 0)
    (hb : ∀ t : ℝ, 0 < t → t ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), f t - f (t-h) ≤ h * (b t+ε)) :
    f T ≤ g T := by
  by_contra! hbad
  let u := fun t => (f t - g t) / (t+1)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 < t+1 := add_pos_of_nonneg_of_pos ht.1 one_pos
  have hu : ContinuousOn u (Set.Icc 0 T) :=
    (hf.sub hc).continuousOn.div (continuous_id'.add continuous_const).continuousOn
      (fun t ht => (hp t ht).ne')
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hu
  have hpos : 0 < u t :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hbad) (hp T ⟨hT, le_rfl⟩)) (hmax ⟨hT, le_rfl⟩)
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne ?_
    intro h
    rw [← h] at hpos
    simp only [u, zero_add, div_one, sub_pos] at hpos
    exact hpos.not_ge h0
  let G (s : ℝ) := g s + u t * (s+1)
  have hle (s : ℝ) (hs : s ∈ Set.Icc 0 t) : f s ≤ G s := by
    have hm : s ∈ Set.Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ (hp s hm)).mp (hmax hm))
  have he : f t = G t := sub_eq_iff_eq_add'.mp
    ((div_eq_iff (hp t ht).ne').mp (show u t = u t from rfl))
  have hd : HasDerivAt G (b t + u t) t := by
    have h := (hg t).add (((hasDerivAt_id' t).add_const 1).const_mul (u t))
    rw [mul_one] at h
    exact h
  exact (lt_add_of_pos_right _ hpos).not_ge (backward_touch ht0 hle he (hb t ht0 ht.2) hd)

end
end IsingStability.Stopped
