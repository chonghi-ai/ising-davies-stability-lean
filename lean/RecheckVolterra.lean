import CoverContract

/-! # Uniform constants from the one-system B.8 estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

open Filter Topology

def volterraFactor (T b : ℝ) :=
  Real.exp ((1/2-b*T)/2) * ((1/2+b*T)/(1/2-b*T))

def volterraRate (T b : ℝ) := (1/2-b*T)/(2*T)

def volterraEnvelope (δ : ℝ) := 8 * Real.exp (1/4) / δ

theorem volterra_uniform (T b δ : ℝ) (ht : 0 < T) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hs : b*T ≤ 1/2-δ) :
    0 < volterraFactor T b ∧ 8 * volterraFactor T b ≤ volterraEnvelope δ ∧
    δ/(2*T) ≤ volterraRate T b := by
  have hh : δ ≤ 1/2-b*T := by linarith only [hs]
  have hp := hδ.trans_le hh
  have hn := mul_nonneg hb ht.le
  refine ⟨by unfold volterraFactor; positivity,?_,div_le_div_of_nonneg_right hh (by positivity)⟩
  have he : Real.exp ((1/2-b*T)/2) ≤ Real.exp (1/4) :=
    Real.exp_le_exp.mpr (by linarith only [hn])
  have hq : (1/2+b*T)/(1/2-b*T) ≤ 1/δ :=
    div_le_div₀ (by norm_num) (by linarith only [hs,hδ]) hδ hh
  calc
    _ ≤ 8 * (Real.exp (1/4) * (1/δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he hq (by positivity) (by positivity)) (by norm_num)
    _ = _ := by unfold volterraEnvelope; ring

variable {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : EndBlock W)

/-- A single-system, statewise estimate. The stationary state need not be given a priori. -/
def VolterraAt (m : ℕ) (T b : ℝ) : Prop :=
  ∀ σ, StationaryState G σ → ∀ ρ, IsState ρ → ∀ t, 0 ≤ t →
    traceNorm (EntryFlow.flow G t ρ - σ) ≤
      4 * volterraFactor T b * m * Real.exp (-volterraRate T b * t) * traceNorm (ρ - σ)

theorem volterra_exponential (hg : IsGKLS G) (m : ℕ) (T b δ : ℝ) (ht : 0 < T)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hs : b*T ≤ 1/2-δ) (hv : VolterraAt G m T b) :
    ExponentialMixing G (volterraEnvelope δ * m) (δ/(2*T)) := by
  obtain ⟨hp,hB,hc⟩ := volterra_uniform T b δ ht hb hδ hs
  have hrate : 0 < volterraRate T b := lt_of_lt_of_le (by positivity) hc
  refine mixing_mono G (B := 8 * volterraFactor T b * m) (by positivity)
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg m)) hc ?_
  obtain ⟨σ,hσ⟩ := stationary_exists G hg
  have h (t : ℝ) (hn : 0 ≤ t) (ρ : Block W) (hρ : IsState ρ) :
      traceNorm (EntryFlow.flow G t ρ - σ) ≤
        8 * volterraFactor T b * m * Real.exp (-volterraRate T b * t) := by
    refine (hv σ hσ ρ hρ t hn).trans ?_
    refine (mul_le_mul_of_nonneg_left (state_distance_le_two ρ σ hρ hσ.1)
      (by positivity : 0 ≤ 4 * volterraFactor T b * m * Real.exp (-volterraRate T b * t))).trans ?_
    exact le_of_eq (by ring)
  refine ⟨σ,hσ,?_,?_⟩
  · intro ρ hρ
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (decay_limit (8 * volterraFactor T b * m) _ hrate) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t hn
    have he := h t hn ρ hρ.1
    rw [hρ.2 t hn] at he
    exact (opNorm_le_traceNorm _ ((state_hermitian hρ.1).sub (state_hermitian hσ.1))).trans he
  intro t hn
  apply mixing_le
  intro ρ hρ
  rw [replacement_state _ _ hρ]
  exact h t hn ρ hρ

end
end IsingStability.Stopped
