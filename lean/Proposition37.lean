import FixedVolume
import FixedPerturb

/-!
# Proposition 3.7, including uniformity over all admissible perturbations

The reference quarter contraction is on traceless Hermitian inputs.
The perturbation estimate holds on the full matrix space. Combining
the two costs exactly another quarter at the stated threshold.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

def AllPerturbations (d L : ℕ) (J h β κ ε H B c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
    (∀ a, IsGKLS (K a)) → WeightBound P (perturbWeight P K) H →
      ExponentialMixing (familyGen J h β κ ε P K Finset.univ) B c

theorem allPerturbations_mono (d L : ℕ) (J h β κ ε H : ℝ) {B c B' c' : ℝ}
    (hB : 0 ≤ B) (hB' : B ≤ B') (hc : c' ≤ c)
    (hm : AllPerturbations d L J h β κ ε H B c) :
    AllPerturbations d L J h β κ ε H B' c' := by
  intro A inst P K dec hK hload
  exact mixing_mono _ hB hB' hc (hm A P K hK hload)

theorem traceNorm_triangle {U : Type} [Fintype U] [DecidableEq U] (X Y : Block U) :
    traceNorm X ≤ traceNorm (X-Y) + traceNorm Y := by
  apply traceNorm_le
  intro A ha
  refine le_trans ?_ (add_le_add (traceNorm_test (X-Y) A ha) (traceNorm_test Y A ha))
  rw [Matrix.sub_mul, map_sub]
  simpa only [sub_zero] using (norm_sub_le_norm_sub_add_norm_sub
    (matrixTrace U (X * A)) (matrixTrace U (Y * A)) (0:ℂ))

variable {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
  (H : ℝ) (hH : 0 < H)

include hl hk hH in
theorem fixed_perturb_mixing (T : ℝ) (hT : 0 < T)
    (hq : ∀ Y : Block (Spin (TorusSite d L)), Y.IsHermitian → matrixTrace _ Y = 0 →
      traceNorm (EntryFlow.flow (referenceGen d L J h β κ) T Y) ≤ (1/4) * traceNorm Y)
    (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1 / (4 * T * ((L^d : ℕ) : ℝ) * H)) :
    AllPerturbations d L J h β κ ε H 4 (Real.log 2 / T) := by
  intro A inst P K dec hK hload
  let D := familyGen J h β κ ε P K Finset.univ
  let D₀ := referenceGen d L J h β κ
  have hp : 0 < L := by omega
  have hb : ε * T * ((L^d : ℕ) : ℝ) * H ≤ 1/4 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * T * ((L^d : ℕ) : ℝ) * H)).mp he']
  refine mixing_from_trace_half D (familyGen_gkls J h β κ ε P K _ hk he hK) T hT ?_
  intro ρ σ hρ hσ
  let Y := ρ - σ
  have hy : Y.IsHermitian := (state_hermitian hρ).sub (state_hermitian hσ)
  have ht : matrixTrace _ Y = 0 := by unfold Y; rw [map_sub,hρ.2,hσ.2,sub_self]
  have hh := fixed_perturb_norm J h β κ ε P K hk he hK H hload T hT.le Y
  have heq : familyGen J h β κ ε P K ∅ = D₀ := by simp [familyGen,D₀,referenceGen]
  rw [heq] at hh
  rw [show EntryFlow.flow D T ρ - EntryFlow.flow D T σ = EntryFlow.flow D T Y from
    (map_sub (flowLinear D T) ρ σ).symm]
  refine (traceNorm_triangle _ (EntryFlow.flow D₀ T Y)).trans ?_
  refine (add_le_add (hh.trans (mul_le_mul_of_nonneg_right hb (traceNorm_nonneg Y)))
    (hq Y hy ht)).trans ?_
  have h2 : traceNorm Y ≤ 2 := state_distance_le_two ρ σ hρ hσ
  linarith only [h2]

include hl hJ hβ hk hH

theorem fixed_volume_threshold :
    ∃ T : ℝ, 0 < T ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / (4 * T * ((L^d : ℕ) : ℝ) * H) →
      AllPerturbations d L J h β κ ε H 4 (Real.log 2 / T) := by
  obtain ⟨T,hT,hq⟩ := reference_quarter (d := d) hl J h β κ hJ hβ hk
  exact ⟨T,hT,fixed_perturb_mixing hl J h β κ hk H hH T hT hq⟩

theorem fixed_volume_stability :
    let D := referenceGen d L J h β κ
    let σ := torusGibbs d L J h β
    (StationaryState D σ ∧ (∀ ρ, StationaryState D ρ → ρ = σ) ∧
      Tendsto (mixingDistance (flowLinear D) (replacement σ)) atTop (𝓝 0)) ∧
    ∃ T ε₀ : ℝ, 0 < T ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      AllPerturbations d L J h β κ ε H 4 (Real.log 2 / T) := by
  obtain ⟨T,hT,hb⟩ := fixed_volume_threshold (d := d) hl J h β κ hJ hβ hk H hH
  have hp : 0 < L := by omega
  exact ⟨gibbs_convergence hl J h β κ hJ hβ hk,T,1 / (4 * T * ((L^d : ℕ) : ℝ) * H),hT,by positivity,hb⟩

end
end IsingStability.Stopped
