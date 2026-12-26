import TraceNormJordan

/-!
# Normalized Jordan decomposition and trace norm contraction

Positive and negative parts have equal trace for traceless Hermitian inputs.
Uniform state estimates extend to every Hermitian matrix, while estimates on
pairs of states extend to the traceless Hermitian subspace with a factor of 1/2.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]

/-- Normalize only positive mass. The zero matrix can use any state. -/
theorem psd_as_state (P : Block U) (hp : psd P) :
    ∃ ρ : Block U, IsState ρ ∧ P = (matrixTrace U P).re • ρ := by
  rcases (psd_trace_nonneg hp).eq_or_lt with h | h
  · obtain ⟨ρ, hρ⟩ := state_exists U
    refine ⟨ρ, hρ, ?_⟩
    rw [← h, zero_smul]
    exact psd_eq_zero_of_trace_re_zero hp h.symm
  · let t := (matrixTrace U P).re
    refine ⟨t⁻¹ • P, ⟨psd_smul (inv_nonneg.mpr h.le) hp, ?_⟩, ?_⟩
    · have he : matrixTrace U P = (t : ℂ) := Complex.ext rfl (psd_trace_im hp)
      rw [map_smul, he, Complex.real_smul, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')
    · exact (smul_inv_smul₀ h.ne' P).symm

theorem jordan_decomposition (Y : Block U) (hy : Y.IsHermitian) (ht : matrixTrace U Y = 0) :
    ∃ ρ σ : Block U, IsState ρ ∧ IsState σ ∧ Y = (traceNorm Y / 2) • (ρ - σ) := by
  obtain ⟨P,N,hp,hn,_,he,hv⟩ := traceNorm_parts Y hy
  obtain ⟨ρ,hρ,hP⟩ := psd_as_state P hp
  obtain ⟨σ,hσ,hN⟩ := psd_as_state N hn
  rw [he, map_sub, sub_eq_zero] at ht
  have hhalf : traceNorm Y / 2 = (matrixTrace U N).re := by rw [hv, ht]; ring
  refine ⟨ρ,σ,hρ,hσ,?_⟩
  rw [hhalf, he, smul_sub]
  exact congrArg₂ (· - ·) (ht ▸ hP : P = (matrixTrace U N).re • ρ) hN

theorem hermitian_state_bound (G : EndBlock U) (C : ℝ)
    (hg : ∀ ρ, IsState ρ → traceNorm (G ρ) ≤ C) (Y : Block U) (hy : Y.IsHermitian) :
    traceNorm (G Y) ≤ C * traceNorm Y := by
  obtain ⟨P,N,hp,hn,_,he,hv⟩ := traceNorm_parts Y hy
  have hb (M : Block U) (hm : psd M) : traceNorm (G M) ≤ C * (matrixTrace U M).re := by
    obtain ⟨ρ,hρ,hM⟩ := psd_as_state M hm
    conv_lhs => rw [hM, map_smul, traceNorm_smul, abs_of_nonneg (psd_trace_nonneg hm)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hg ρ hρ) (psd_trace_nonneg hm)
  rw [hv, he, map_sub, mul_add]
  exact (traceNorm_sub_le _ _).trans (add_le_add (hb P hp) (hb N hn))

theorem traceNorm_contract (G : EndBlock U) (hg : ∀ ρ, IsState ρ → IsState (G ρ))
    (Y : Block U) (hy : Y.IsHermitian) : traceNorm (G Y) ≤ traceNorm Y := by
  have h := hermitian_state_bound G 1
    (fun ρ hρ => (traceNorm_state (G ρ) (hg ρ hρ)).le) Y hy
  rwa [one_mul] at h

theorem traceless_pair_bound (G : EndBlock U) (K : ℝ)
    (hg : ∀ ρ σ, IsState ρ → IsState σ → traceNorm (G ρ - G σ) ≤ K)
    (Y : Block U) (hy : Y.IsHermitian) (ht : matrixTrace U Y = 0) :
    traceNorm (G Y) ≤ (K/2) * traceNorm Y := by
  obtain ⟨ρ,σ,hρ,hσ,he⟩ := jordan_decomposition Y hy ht
  have hn := div_nonneg (traceNorm_nonneg Y) (by norm_num : (0:ℝ) ≤ 2)
  conv_lhs => rw [he, map_smul, map_sub, traceNorm_smul, abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (hg ρ σ hρ hσ) hn).trans_eq (by ring)

theorem traceless_bound (G : EndBlock U) (C : ℝ)
    (hg : ∀ ρ, IsState ρ → traceNorm (G ρ) ≤ C)
    (Y : Block U) (hy : Y.IsHermitian) (ht : matrixTrace U Y = 0) :
    traceNorm (G Y) ≤ C * traceNorm Y := by
  have h := traceless_pair_bound G (C+C)
    (fun ρ σ hρ hσ => (traceNorm_sub_le _ _).trans (add_le_add (hg ρ hρ) (hg σ hσ))) Y hy ht
  rwa [add_self_div_two] at h

end
end IsingStability.Stopped
