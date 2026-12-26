import StateDefs
import StationaryFlow
import PureSpectral

/-!
# A stationary state on every nonempty finite system

The density matrices form a compact set. Choose a minimizer of the
norm of Dρ there. A time average of duration T is again a density
matrix and its image under D has norm at most 2/T, so the minimum
vanishes. No prior convergence of the semigroup is assumed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem state_opNorm_le_one (ρ : Block U) (hρ : IsState ρ) : ‖ρ‖ ≤ 1 := by
  have h : ρ.IsHermitian := hρ.1.1
  have htr : ρ.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  have hsum : ∑ i, h.eigenvalues i = 1 := by
    rw [← htr, show ρ.trace = 1 from hρ.2, Complex.one_re]
  rw [hermitian_norm_eigenvalues _ h]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hn := psd_eigenvalue_nonneg ρ hρ.1 h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn i)]
  exact (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq hsum

theorem state_compact (U : Type) [Fintype U] [DecidableEq U] :
    IsCompact {ρ : Block U | IsState ρ} := by
  refine (isCompact_closedBall (0 : Block U) 1).of_isClosed_subset (isClosed_state U) ?_
  intro ρ hρ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact state_opNorm_le_one ρ hρ

theorem stationary_iff_generator (D : EndBlock U) (ρ : Block U) :
    StationaryState D ρ ↔ IsState ρ ∧ D ρ = 0 :=
  ⟨fun h => ⟨h.1, generator_zero_of_fixed D ρ h.2⟩,
   fun h => ⟨h.1, fun t _ => fixed_of_generator_zero D ρ h.2 t⟩⟩

variable (D : EndBlock U) (hD : IsGKLS D) (ρ : Block U) (hρ : IsState ρ)

def orbitMean (T : ℝ) : Block U := T⁻¹ • taggedIntegral T (fun s => EntryFlow.flow D s ρ)

include hD hρ in
theorem orbitMean_state (T : ℝ) (ht : 0 < T) : IsState (orbitMean D ρ T) := by
  have hi := orbit_integrable D ρ T ht.le
  have hs (t : ℝ) (h : t ∈ Set.Icc 0 T) := state_flow D hD t h.1 ρ hρ
  constructor
  · have he : Continuous (EntryFlow.encode : Block U → EntryFlow.Coords U) :=
      continuous_pi fun i => continuous_id'.matrix_elem i.1 i.2
    have hc : IsClosed {Y : Block U | psd Y} := EntryFlow.psd_closed.preimage he
    exact psd_smul (inv_nonneg.mpr ht.le) (hi.mem_closed_cone ht.le hc psd_zero
      (fun _ _ ha hb => psd_add ha hb) (fun _ hr _ ha => psd_smul hr ha)
      (fun t h => (hs t h).1))
  · have htr : matrixTrace U (taggedIntegral T (fun t => EntryFlow.flow D t ρ)) = T • (1:ℂ) :=
      ((hi.map (matrixTrace U).toContinuousLinearMap).congr
        (g := fun _ => 1) (fun t h => (hs t h).2)).unique (hasTaggedIntegral_const T 1) ht.le
    rw [orbitMean, map_smul, htr, inv_smul_smul₀ ht.ne']

include hD hρ in
theorem orbitMean_bound (T : ℝ) (ht : 0 < T) :
    ‖D (orbitMean D ρ T)‖ ≤ 2 / T := by
  rw [orbitMean, map_smul, orbit_integral_generator D ρ T ht.le, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.mpr ht.le)
  exact (add_le_add (state_opNorm_le_one _ (state_flow D hD T ht.le ρ hρ))
    (state_opNorm_le_one ρ hρ)).trans_eq one_add_one_eq_two

theorem stationary_exists [Nonempty U] (D : EndBlock U) (hD : IsGKLS D) :
    ∃ σ, StationaryState D σ := by
  have hc : Continuous (fun σ => ‖D σ‖) := D.toContinuousLinearMap.continuous.norm
  obtain ⟨σ,hσ,hmin⟩ := (state_compact U).exists_isMinOn (state_exists U) hc.continuousOn
  refine ⟨σ, (stationary_iff_generator D σ).mpr ⟨hσ, ?_⟩⟩
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let T := 3 / ‖D σ‖
  have ht : 0 < T := div_pos (by norm_num) hp
  have hb : ‖D σ‖ ≤ 2 / T :=
    (hmin (orbitMean_state D hD σ hσ T ht)).trans (orbitMean_bound D hD σ hσ T ht)
  have bad := (le_div_iff₀ ht).mp hb
  rw [show ‖D σ‖ * T = 3 from mul_div_cancel₀ 3 hp.ne'] at bad
  norm_num at bad

end
end IsingStability.Stopped
