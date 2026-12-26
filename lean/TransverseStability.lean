import TransverseLocal
import Proposition37
import UniformMixing
import Theorem51
import TorusTime
import HeatDiagonal
import HeatDistance
import UpgradeDistance
import ComparisonTest
import LogConverse
import Theorem52
import RangeStability
import ThermoUpgrade
import ThermoConverse
import TorusLimit
import RangeConverse
import FullTorus

/-! ## BathSmall -/
/-! # Unequal transverse weights

The following results specialize the argument of Proposition37, UniformMixing
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- Proposition37 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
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

theorem fixed_volume_threshold [Damped κ] :
    ∃ T : ℝ, 0 < T ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / (4 * T * ((L^d : ℕ) : ℝ) * H) →
      AllPerturbations d L J h β κ ε H 4 (Real.log 2 / T) := by
  obtain ⟨T,hT,hq⟩ := reference_quarter (d := d) hl J h β κ hJ hβ hk
  exact ⟨T,hT,fixed_perturb_mixing hl J h β κ hk H hH T hT hq⟩

theorem fixed_volume_stability [Damped κ] :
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
end IsingStability.Stopped.Weighted

/- UniformMixing -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

def SizeEstimate (d L : ℕ) (J h β κ H ε c : ℝ) : Prop :=
  AllPerturbations d L J h β κ ε H (8 * ((L^d : ℕ) : ℝ)) c

def UniformStability (d : ℕ) (J h β κ H : ℝ) : Prop :=
  ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    SizeEstimate d L J h β κ H ε c

structure CriterionConclusion (d R : ℕ) (J h β κ H T threshold : ℝ) : Prop where
  positive : 0 < threshold ∧ 0 < Real.log 2 / T
  large : ∀ L : ℕ, 2*R+3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ threshold →
    SizeEstimate d L J h β κ H ε (Real.log 2 / T)
  uniform : UniformStability d J h β κ H

theorem small_size_estimate {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) [Damped κ] (H : ℝ) (hH : 0 < H) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      SizeEstimate d L J h β κ H ε c := by
  obtain ⟨T,ε₀,hT,he₀,hb⟩ := (fixed_volume_stability (d := d) hl J h β κ hJ hβ hk H hH).2
  have hp : 0 < L := by omega
  have hn : (1:ℝ) ≤ ((L^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero d hp.ne')
  refine ⟨ε₀,_,he₀,div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hT,?_⟩
  intro ε he hε
  exact allPerturbations_mono d L J h β κ ε H (by norm_num : (0:ℝ) ≤ 4)
    (by linarith only [hn]) le_rfl (hb ε he hε)

theorem criterion_of_large (d R : ℕ) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) [Damped κ]
    (H : ℝ) (hH : 0 < H) (T : ℝ) (hT : 0 < T) (threshold : ℝ) (hp : 0 < threshold)
    (hl : ∀ L : ℕ, 2*R+3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ threshold →
      SizeEstimate d L J h β κ H ε (Real.log 2 / T)) :
    CriterionConclusion d R J h β κ H T threshold := by
  have hc := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hT
  refine ⟨⟨hp,hc⟩,hl,?_⟩
  let P := fun (L : ℕ) (ε c : ℝ) => SizeEstimate d L J h β κ H ε c
  refine uniform_of_small_large P (2*R+3) ?_
    (fun _ hL _ => small_size_estimate hL J h β κ hJ hβ hk H hH)
    ⟨threshold,_,hp,hc,fun L _ => hl L⟩
  intro L _ ε _ c c' hrate hmix
  exact allPerturbations_mono d L J h β κ ε H
    (by positivity : (0:ℝ) ≤ 8 * ((L^d : ℕ) : ℝ)) le_rfl hrate hmix

end
end IsingStability.Stopped.Weighted

/-! ## BathCriterion -/
/-! # Unequal transverse weights

The following results specialize the argument of Theorem51
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- Theorem51 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

def reducedThreshold (d R : ℕ) (J h β κ H T : ℝ) : ℝ :=
  min 1 (1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
    dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T)))

variable {d b : ℕ} (hd : 0 < d) (R : ℕ) (hb : 2*R+3 ≤ b) (J h β κ : ℝ)
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (T : ℝ) (hT : 1 ≤ T) (H : ℝ) (hH : 0 < H)

include hd hb hJ hβ hk hH

include hT in
theorem finite_size_criterion [Damped κ]
    (hr : (R : ℝ) = originalSlope d κ H * T)
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + 6 * Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4) :
    CriterionConclusion d R J h β κ H T (originalThreshold d R κ H T) := by
  have ht := zero_lt_one.trans_le hT
  refine criterion_of_large d R J h β κ hJ hβ hk H hH T ht _
    (original_threshold_pos d R κ H T hk hH ht) ?_
  intro L hl ε he he' A inst P K dec hK hload
  exact mixing_from_Q_half _ (familyGen_gkls J h β κ ε P K _ hk he hK) T ht
    fun O hO => one_step_half_v2 hd R hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO
      H hH hload hr htest he'

include hT in
theorem finite_size_criterion_max [Damped κ] (hr : 4 ≤ R)
    (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ))
    (htest : max (boxVol d (R-2) * uTorus d b (by omega) J h β T)
      ((boxVol d R + 1) * Real.exp (-dephasingRate d J h β κ*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4) :
    CriterionConclusion d R J h β κ H T (reducedThreshold d R J h β κ H T) := by
  have ht := zero_lt_one.trans_le hT
  have hp : 0 < reducedThreshold d R J h β κ H T :=
    lt_min zero_lt_one (one_step_threshold_pos d R H _ T hH (dephasingRate_pos d J h β κ hk) ht)
  refine criterion_of_large d R J h β κ hJ hβ hk H hH T ht _ hp ?_
  intro L hl ε he he' A inst P K dec hK hload
  obtain ⟨he1,hε⟩ := le_min_iff.mp he'
  exact mixing_from_Q_half _ (familyGen_gkls J h β κ ε P K _ hk he hK) T ht
    fun O hO => one_step_half_max hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
      H hH.le hload hshort htest hε

theorem finite_size_criterion_nat [Damped κ] (n : ℕ) (hn : 1 ≤ n)
    (hr : R = originalSlope d κ H * n)
    (htest : boxVol d R * (uTorus d b (by omega) J h β n + 6 * Real.exp (-(n:ℝ)) +
      2 * Real.exp (-dephasingRate d J h β κ*n)) ≤ 1/4) :
    CriterionConclusion d R J h β κ H n (originalThreshold d R κ H n) :=
  finite_size_criterion hd R hb J h β κ hJ hβ hk n (by exact_mod_cast hn)
    H hH (by exact_mod_cast hr) htest

end
end IsingStability.Stopped.Weighted

/-! ## BathTime -/
/-! # Unequal transverse weights

The following results specialize the argument of TorusTime, HeatDiagonal, HeatDistance
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- TorusTime -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open Filter Topology
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hl hJ hβ hk

theorem gibbs_time_exists [Damped κ] (a : ℝ) (ha : 0 < a) :
    ∃ s : ℝ, 0 ≤ s ∧
      mixingDistance (flowLinear (referenceGen d L J h β κ))
        (replacement (torusGibbs d L J h β)) s ≤ a := by
  have hlim := (gibbs_convergence (d := d) hl J h β κ hJ hβ hk).2.2
  obtain ⟨t,ht,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and (hlim.eventually (gt_mem_nhds ha))).exists
  exact ⟨t,ht,le_of_lt hb⟩

theorem gibbs_time_decay [Damped κ] (T : ℝ) (hT : 0 < T)
    (hb : mixingTime (referenceGen d L J h β κ) (torusGibbs d L J h β) (1/2) ≤ T)
    (t : ℝ) (ht : T ≤ t) :
    let D := mixingDistance (flowLinear (referenceGen d L J h β κ))
      (replacement (torusGibbs d L J h β))
    D t ≤ (1/2:ℝ)^⌊t/T⌋₊ ∧ D t < 2 * Real.exp (-(Real.log 2 / T)*t) :=
  mixingDistance_half_decay _ (zero_gen_gkls J h β κ hk) _ (gibbs_stationary hl J h β κ hk)
    T hT (gibbs_time_exists hl J h β κ hJ hβ hk _ (by norm_num)) hb t ht

end
end IsingStability.Stopped.Weighted

/- HeatDiagonal -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

variable (κ : ℝ)

theorem reference_diagonal_gen (f : Spin (TorusSite d L) → ℝ) :
    observableDual (referenceGen d L J h β κ) (heatDiag f) =
      heatDiag (heatQ (torusProb J h β) f) := by
  rw [referenceGen, dual_sum, sum_at]
  ext σ τ
  rw [Matrix.sum_apply]
  by_cases he : σ = τ
  · subst τ
    simp only [heatDiag, torusSite_diagonal, Matrix.diagonal_apply_eq,
      torus_heatQ_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.real_smul]
  · simp only [heatDiag, torusSite_diagonal, Matrix.diagonal_apply_ne _ he, Finset.sum_const_zero]

theorem reference_diagonal_flow (t : ℝ) (f : Spin (TorusSite d L) → ℝ) :
    EntryFlow.flow (observableDual (referenceGen d L J h β κ)) t (heatDiag f) =
      heatDiag (evolveAt (heatQ (torusProb J h β)) t f) :=
  heatDiag_evolve _ _ (reference_diagonal_gen J h β κ) t f

end
end IsingStability.Stopped.Weighted

/- HeatDistance -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

section Tests
variable {U : Type} [Fintype U] [DecidableEq U]

end Tests

variable {d L : ℕ}

theorem heat_test_bound (hl : 3 ≤ L) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (f : Spin (TorusSite d L) → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : Spin (TorusSite d L)) :
    |evolveAt (heatQ (torusProb J h β)) t f x - ∑ y, gibbsProb J h β y * f y| ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t := by
  let D := referenceGen d L J h β κ
  let σ := torusGibbs d L J h β
  have hD : IsGKLS D := zero_gen_gkls J h β κ hk
  have hσ : StationaryState D σ := gibbs_stationary hl J h β κ hk
  have hρ := heat_point_state x
  have hb := mixing_test _ _ (gkls_semigroup D hD) (gkls_replacement D hD σ hσ) t ht _ hρ
  rw [flowLinear_apply, replacement_state σ _ hρ] at hb
  have hn : ‖heatDiag f‖ ≤ 1 := by
    rw [heat_diag_norm]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (Real.norm_eq_abs _).le.trans (hf i)
  have hh := (traceNorm_test _ (heatDiag f) hn).trans hb
  rw [Matrix.sub_mul, map_sub, trace_flow_dual_real D hD, flowDual_eq_exp D hD,
    matrixTrace_single_mul] at hh
  unfold D σ at hh
  rw [reference_diagonal_flow, heat_gibbs_trace, heatDiag, Matrix.diagonal_apply_eq,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

theorem heat_gap_le_distance (hl : 3 ≤ L) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (i : TorusSite d L) :
    heatGap (torusProb J h β) t i ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t := by
  have hi : ∀ x, |spinObs i x| ≤ 1 := by
    intro x
    simp only [spinObs, spinSign]
    split <;> norm_num
  have hplus := (abs_le.mp (heat_test_bound hl J h β κ t hk ht (spinObs i) hi (fun _ => true))).2
  have hminus := (abs_le.mp (heat_test_bound hl J h β κ t hk ht (spinObs i) hi (fun _ => false))).1
  unfold heatGap
  linarith only [hplus,hminus]

theorem uTorus_le_distance (d L : ℕ) (hl : 3 ≤ L) (J h β κ t : ℝ) (hk : 0 ≤ κ) (ht : 0 ≤ t) :
    uTorus d L hl J h β t ≤
      mixingDistance (flowLinear (referenceGen d L J h β κ)) (replacement (torusGibbs d L J h β)) t :=
  heat_gap_le_distance hl J h β κ t hk ht _

end
end IsingStability.Stopped.Weighted

/-! ## BathUpgrade -/
/-! # Unequal transverse weights

The following results specialize the argument of UpgradeDistance, ComparisonTest, LogConverse, Theorem52
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- UpgradeDistance -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open Filter Topology
noncomputable section

def gibbsHalfTime (d : ℕ) (J h β κ : ℝ) (b : ℕ) : ℝ :=
  mixingTime (referenceGen d b J h β κ) (torusGibbs d b J h β) (1/2)

def gibbsDistance (d b : ℕ) (J h β κ t : ℝ) : ℝ :=
  mixingDistance (flowLinear (referenceGen d b J h β κ)) (replacement (torusGibbs d b J h β)) t

variable (d : ℕ) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
include hJ hβ hk

theorem gibbs_half_pos [Damped κ] (b : ℕ) (hb : 3 ≤ b) : 0 < gibbsHalfTime d J h β κ b := by
  have he := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J h β κ hk) _
    (gibbs_stationary hb J h β κ hk) (1/2)
    (gibbs_time_exists (d := d) hb J h β κ hJ hβ hk _ (by norm_num))
    (gibbsHalfTime d J h β κ b) le_rfl
  refine lt_of_le_of_ne he.1 fun hu => ?_
  have h0 := he.2
  rw [← hu] at h0
  have hbad := (uTorus_le_distance d b hb J h β κ 0 hk le_rfl).trans h0
  rw [uTorus_zero] at hbad
  norm_num at hbad

theorem upgrade_sandwich [Damped κ] (s n : ℕ) (T : ℝ) (hT : 0 < T)
    (hb : gibbsHalfTime d J h β κ (2*s*n+3) ≤ T) (ht : T ≤ (n:ℝ)) :
    0 ≤ boxVol d (s*n) * comparisonGap d s J h β n ∧
    boxVol d (s*n) * comparisonGap d s J h β n ≤
      boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n ∧
    boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n ≤
      boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/T⌋₊ := by
  have hv := (boxVol_pos d (s*n)).le
  have hl : 3 ≤ 2*s*n+3 := by omega
  exact ⟨mul_nonneg hv (uTorus_mem d _ hl J h β n hJ hβ (by positivity)).1,
    mul_le_mul_of_nonneg_left (uTorus_le_distance d _ hl J h β κ n hk (by positivity)) hv,
    mul_le_mul_of_nonneg_left (gibbs_time_decay hl J h β κ hJ hβ hk T hT hb n ht).1 hv⟩

theorem upgrade_limits [Damped κ] (s : ℕ) (u : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, gibbsHalfTime d J h β κ (2*s*n+3) ≤ u n)
    (ho : Tendsto (fun n : ℕ => u n * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * comparisonGap d s J h β n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * (1/2:ℝ)^⌊(n:ℝ)/u n⌋₊) atTop (𝓝 0) := by
  have hp : ∀ᶠ n in atTop, 0 < u n :=
    hb.mono fun n hn => (gibbs_half_pos d J h β κ hJ hβ hk _ (by omega)).trans_le hn
  have hf := floor_box_decay d s u hp ho
  have he := ((hp.and hb).and (slow_eventually_le u hp ho)).mono fun n h' =>
    upgrade_sandwich d J h β κ hJ hβ hk s n (u n) h'.1.1 h'.1.2 h'.2
  exact ⟨squeeze_zero' (he.mono fun _ h' => h'.1)
      (he.mono fun _ h' => h'.2.1.trans h'.2.2) hf,
    squeeze_zero' (he.mono fun _ h' => h'.1.trans h'.2.1) (he.mono fun _ h' => h'.2.2) hf, hf⟩

theorem equation_56 [Damped κ] (s : ℕ) (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * comparisonGap d s J h β n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) * gibbsDistance d (2*s*n+3) J h β κ n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => boxVol d (s*n) *
      (1/2:ℝ)^⌊(n:ℝ)/polyTime d (2*s*n+3) a q⌋₊) atTop (𝓝 0) :=
  upgrade_limits d J h β κ hJ hβ hk s _ (.of_forall fun n => hb _ (by omega))
    (polyTime_slow d s a q ha hq)

end
end IsingStability.Stopped.Weighted

/- ComparisonTest -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open Filter Topology
noncomputable section

theorem eventual_v2_test (d : ℕ) (J h β κ H : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) [Damped κ]
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) :
    let s := originalSlope d κ H
    ∀ᶠ n in atTop, comparisonMajorant d s (dephasingRate d J h β κ) n
      (comparisonGap d s J h β n) ≤ 1/4 := by
  intro s
  have hlim := comparison_majorant_zero d s _ (dephasingRate_pos d J h β κ hk) _
    (equation_56 d J h β κ hJ hβ hk s a q ha hq hb).1
  exact (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).mono fun _ h => h.le

end
end IsingStability.Stopped.Weighted

/- LogConverse -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ}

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
end IsingStability.Stopped.Weighted

/- Theorem52 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open Filter Topology
noncomputable section

def StableForAllBudgets (d : ℕ) (J h β κ : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → UniformStability d J h β κ H

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hd hJ hβ hk

theorem upgrade_v2_witness [Damped κ] (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q)
    (H : ℝ) (hH : 0 < H) :
    let s := originalSlope d κ H
    ∃ n : ℕ, 1 ≤ n ∧ comparisonMajorant d s (dephasingRate d J h β κ) n
      (comparisonGap d s J h β n) ≤ 1/4 ∧
      CriterionConclusion d (s*n) J h β κ H n (originalThreshold d (s*n) κ H n) := by
  intro s
  have hev := eventual_v2_test d J h β κ H hJ hβ hk a q ha hq hb
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and hev).exists
  have hl : 2*(s*n)+3 ≤ 2*s*n+3 := by rw [mul_assoc]
  exact ⟨n,hn,ht,finite_size_criterion_nat hd (s*n) hl J h β κ hJ hβ hk H hH n hn rfl ht⟩

theorem stability_of_polylog_mixing [Damped κ] (a q : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hb : ∀ b, 3 ≤ b → gibbsHalfTime d J h β κ b ≤ polyTime d b a q) :
    StableForAllBudgets d J h β κ := by
  intro H hH
  obtain ⟨_,_,_,hc⟩ := upgrade_v2_witness hd J h β κ hJ hβ hk a q ha hq hb H hH
  exact hc.uniform

theorem stability_from_one_budget [Damped κ] (H : ℝ) (hH : 0 < H)
    (hs : UniformStability d J h β κ H) : StableForAllBudgets d J h β κ := by
  obtain ⟨a,ha,hb⟩ := log_time_of_stability J h β κ H hk hH hs
  exact stability_of_polylog_mixing hd J h β κ hJ hβ hk a 1 ha zero_lt_one hb

theorem polylog_mixing_iff_stable [Damped κ] :
    HasPolyTime d (gibbsHalfTime d J h β κ) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨a,q,ha,hq,hb⟩
    exact stability_of_polylog_mixing hd J h β κ hJ hβ hk a q ha hq hb
  · intro hs
    obtain ⟨a,ha,hb⟩ := log_time_of_stability J h β κ 1 hk zero_lt_one (hs 1 zero_lt_one)
    exact ⟨a,1,ha,zero_lt_one,hb⟩

theorem log_mixing_iff_stable [Damped κ] :
    HasLogTime d (gibbsHalfTime d J h β κ) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨a,ha,hb⟩
    exact stability_of_polylog_mixing hd J h β κ hJ hβ hk a 1 ha zero_lt_one hb
  · intro hs
    exact log_time_of_stability J h β κ 1 hk zero_lt_one (hs 1 zero_lt_one)

end
end IsingStability.Stopped.Weighted

/-! ## BathLimit -/
/-! # Unequal transverse weights

The following results specialize the argument of RangeStability, ThermoUpgrade, ThermoConverse, TorusLimit, RangeConverse
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- RangeStability -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

def RangeStability (d : ℕ) (J h β κ r ν : ℝ) : Prop :=
  ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
      (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
      (∀ a, IsGKLS (K a)) → RangeBound P r → StrengthBound P (perturbWeight P K) ν →
        ExponentialMixing (familyGen J h β κ ε P K Finset.univ) (8 * ((L^d : ℕ) : ℝ)) c

variable {d : ℕ}

theorem range_stability_of_uniform (J h β κ r ν : ℝ) (hr : 0 ≤ r)
    (hs : UniformStability d J h β κ ((2*r+1)^d * ν)) :
    RangeStability d J h β κ r ν := by
  obtain ⟨ε₀,c,he,hc,hu⟩ := hs
  refine ⟨ε₀,c,he,hc,?_⟩
  intro L hL ε hε hε₀ A inst P K dec hK hP hν
  exact hu L hL ε hε hε₀ A P K hK (perturb_weight_of_range P K r ν hr hP hν)

theorem range_stability_of_budgets (J h β κ : ℝ)
    (hs : StableForAllBudgets d J h β κ) (r ν : ℝ) (hr : 0 ≤ r) (hν : 0 < ν) :
    RangeStability d J h β κ r ν :=
  range_stability_of_uniform J h β κ r ν hr (hs _ (by positivity))

end
end IsingStability.Stopped.Weighted

/- ThermoUpgrade -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open Filter Topology
noncomputable section

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : PairComparison d J h β)

include hd hJ hβ hk hp

theorem relaxation_v2_witness [Damped κ] (C c : ℝ) (hc : 0 < c)
    (he : ∀ t : ℝ, 0 ≤ t → uInfinity d J h β t ≤ C * Real.exp (-c*t))
    (H : ℝ) (hH : 0 < H) :
    let s := originalSlope d κ H
    ∃ n : ℕ, 1 ≤ n ∧ ∃ b : ℕ, ∃ hb : 2*s*n+3 ≤ b,
      comparisonMajorant d s (dephasingRate d J h β κ) n
        (uTorus d b (by omega) J h β n) < 1/4 ∧
      CriterionConclusion d (s*n) J h β κ H n (originalThreshold d (s*n) κ H n) := by
  intro s
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (limit_exponential_test d s _ (dephasingRate_pos d J h β κ hk) _ C c hc he)).exists
  obtain ⟨b,hb,hb'⟩ := (finite_test_of_limit hp s _ n ht).exists
  rw [sideGap_eq _ _ _ _ _ b (by omega)] at hb'
  have hl : 2*(s*n)+3 ≤ b := by rw [← mul_assoc]; exact hb
  exact ⟨n,hn,b,hb,hb',finite_size_criterion_nat hd _ hl J h β κ hJ hβ hk H hH n hn rfl hb'.le⟩

theorem stability_of_limit_relaxation [Damped κ] (C c : ℝ) (_hC : 0 < C) (hc : 0 < c)
    (he : ∀ t : ℝ, 0 ≤ t → uInfinity d J h β t ≤ C * Real.exp (-c*t)) :
    StableForAllBudgets d J h β κ := by
  intro H hH
  obtain ⟨_,_,_,_,_,hr⟩ := relaxation_v2_witness hd J h β κ hJ hβ hk hp C c hc he H hH
  exact hr.uniform

end
end IsingStability.Stopped.Weighted

/- ThermoConverse -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

theorem empty_family_gap {d b : ℕ} (hb : 3 ≤ b) (J h β κ H c : ℝ) (hk : 0 ≤ κ)
    (hH : 0 ≤ H) (hs : SizeEstimate d b J h β κ H 0 c) (t : ℝ) (ht : 0 ≤ t) :
    uTorus d b hb J h β t ≤ 8*((b^d:ℕ):ℝ)*Real.exp (-c*t) := by
  obtain ⟨σ,_,hu,hm⟩ := empty_family_mixing J h β κ H c hH hs
  rw [← hu _ (gibbs_stationary hb J h β κ hk)] at hm
  exact (uTorus_le_distance d b hb J h β κ t hk ht).trans (hm t ht)

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hk : 0 ≤ κ)
    (hp : PairComparison d J h β)

include hd hk hp

theorem limit_rates_of_stability (H : ℝ) (hH : 0 < H) (hs : UniformStability d J h β κ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, q < c → ∀ t : ℝ, 0 ≤ t →
      uInfinity d J h β t ≤ thermoPrefactor d c q * Real.exp (-q*t) := by
  obtain ⟨_,c,hε,hc,hu⟩ := hs
  refine ⟨c,hc,thermo_rate_transfer hd hp c hc ?_⟩
  intro b hb
  exact empty_family_gap hb J h β κ H c hk hH.le (hu b hb 0 le_rfl hε.le)

theorem limit_relaxation_of_stability (H : ℝ) (hH : 0 < H)
    (hs : UniformStability d J h β κ H) : GapRelaxation (uInfinity d J h β) := by
  obtain ⟨c,hc,ht⟩ := limit_rates_of_stability hd J h β κ hk hp H hH hs
  have hq : c/2 < c := by linarith
  exact ⟨_,c/2,thermoPrefactor_pos hd c _ hc hq,by positivity,ht (c/2) hq⟩

theorem limit_relaxation_iff_stable [Damped κ] (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    GapRelaxation (uInfinity d J h β) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨C,c,hC,hc,he⟩
    exact stability_of_limit_relaxation hd J h β κ hJ hβ hk hp C c hC hc he
  · intro hs
    exact limit_relaxation_of_stability hd J h β κ hk hp 1 zero_lt_one (hs 1 zero_lt_one)

end
end IsingStability.Stopped.Weighted

/- TorusLimit -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section
open Filter Topology

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hd hJ hβ

variable (κ : ℝ) (hk : 0 ≤ κ)
include hk

theorem torus_relaxation_iff_stability [Damped κ] :
    GapRelaxation (uInfinity d J h β) ↔ StableForAllBudgets d J h β κ :=
  limit_relaxation_iff_stable hd J h β κ hk (torus_pair_comparison hd J h β hJ hβ) hJ hβ

end
end IsingStability.Stopped.Weighted

/- RangeConverse -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

def FixedRangeMixing (d : ℕ) (J h β κ : ℝ) : Prop :=
  ∀ r ν : ℝ, 0 ≤ r → 0 < ν →
    ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
      (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
      (∀ a, IsGKLS (K a)) → RangeBound P r → StrengthBound P (perturbWeight P K) ν →
        ExponentialMixing (familyGen J h β κ ε P K Finset.univ) (C * ((L^d : ℕ) : ℝ)) c

variable {d : ℕ} (J h β κ : ℝ)

theorem fixed_range_of_weighted (hs : StableForAllBudgets d J h β κ) :
    FixedRangeMixing d J h β κ := by
  intro r ν hr hν
  obtain ⟨ε₀,c,hε,hc,hu⟩ := range_stability_of_budgets J h β κ hs r ν hr hν
  exact ⟨ε₀,8,c,hε,by norm_num,hc,hu⟩

theorem fixed_range_to_log (hk : 0 ≤ κ) (hs : FixedRangeMixing d J h β κ) :
    HasLogTime d (gibbsHalfTime d J h β κ) := by
  obtain ⟨ε₀,C,c,hε,hC,hc,hu⟩ := hs 0 1 le_rfl zero_lt_one
  refine ⟨_, show 0 < (|Real.log (2*C)| + 1)/c by positivity, ?_⟩
  intro L hL
  let P : Empty → TorusSite d L → Prop := fun _ _ => False
  let K : ∀ a, EndBlock (Spin {x // P a x}) := fun a => a.elim
  have hν : StrengthBound P (perturbWeight P K) 1 := by intro x; simp
  have hm : ExponentialMixing (referenceGen d L J h β κ) (C * ((L^d:ℕ):ℝ)) c := by
    simpa only [familyGen, zero_smul, add_zero, referenceGen] using
      hu L hL 0 le_rfl hε.le Empty P K (fun a => a.elim) (fun a => a.elim) hν
  exact (exp_mixing_time_bound _ (zero_gen_gkls J h β κ hk) _ c (by positivity) hc hm
    _ (gibbs_stationary hL J h β κ hk) (1/2) (by norm_num)).trans
    (arbitrary_log_scale d L hL C c hC hc)

theorem fixed_range_iff_weighted [Damped κ] (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    FixedRangeMixing d J h β κ ↔ StableForAllBudgets d J h β κ :=
  ⟨fun hs => (log_mixing_iff_stable hd J h β κ hJ hβ hk).mp
    (fixed_range_to_log J h β κ hk hs),fixed_range_of_weighted J h β κ⟩

theorem finite_volume_equivalences [Damped κ] (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    (GapRelaxation (uInfinity d J h β) ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
    (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ) :=
  let hq := polylog_mixing_iff_stable hd J h β κ hJ hβ hk
  ⟨(torus_relaxation_iff_stability hd J h β hJ hβ κ hk).trans hq.symm,
    hq.trans (fixed_range_iff_weighted J h β κ hd hJ hβ hk).symm⟩

end
end IsingStability.Stopped.Weighted

/-! ## BathCharacterization -/
/-! # Dynamical equivalences and exact scope of the phase inputs -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀]
def FullTorusCharacterization (d : ℕ) (J h β βc κ : ℝ) (g : ℝ → ℝ) : Prop :=
  (IsingRegion d h β βc ↔ GapRelaxation g) ∧
  (GapRelaxation g ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
  (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ) ∧
  (FixedRangeMixing d J h β κ ↔ StableForAllBudgets d J h β κ)

variable {d : ℕ} (hd : 0 < d) (J h β βc κ : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
include hd hJ hβ hk

theorem transfer_characterization (hα : 0 < dephasingRate d J h β κ)
    (g : ℝ → ℝ) (ht : IsingStability.Stopped.FullTorusCharacterization d J h β βc κ g) :
    FullTorusCharacterization d J h β βc κ g := by
  have := (damped_iff d J h β κ hk).mpr hα
  have he := finite_volume_equivalences J h β κ hd hJ.le hβ hk
  have hu := IsingStability.Stopped.finite_volume_equivalences J h β κ hd hJ.le hβ hk
  exact ⟨ht.1,ht.2.1.trans (hu.1.symm.trans he.1),he.2,
    fixed_range_iff_weighted J h β κ hd hJ.le hβ hk⟩

theorem full_torus_characterization (hα : 0 < dephasingRate d J h β κ)
    (hs : 2 ≤ d → MSWInput d (βc*J)) (hcd : CDRInput d)
    (hm : MOWeakInput d) (hz : MOSubcriticalInput d J βc) :
    FullTorusCharacterization d J h β βc κ (uInfinity d J h β) :=
  transfer_characterization hd J h β βc κ hJ hβ hk hα _
    (IsingStability.Stopped.full_torus_characterization hd J h β βc κ hJ hβ hk hs hcd hm hz)

theorem full_torus_marked (hα : 0 < dephasingRate d J h β κ)
    (g : ℝ → ℝ) (hg : MarkedClockInput d J h β g)
    (ht : FullTorusCharacterization d J h β βc κ (uInfinity d J h β)) :
    FullTorusCharacterization d J h β βc κ g := by
  have he := (IsingStability.Stopped.marked_relaxation_iff_stable hd J h β hJ.le hβ g hg κ hk).trans
    (IsingStability.Stopped.torus_relaxation_iff_stability hd J h β hJ.le hβ κ hk).symm
  have := (damped_iff d J h β κ hk).mpr hα
  exact ⟨ht.1.trans he.symm,he.trans (finite_volume_equivalences J h β κ hd hJ.le hβ hk).1,ht.2.2⟩

theorem rapid_requires_region (hα : 0 < dephasingRate d J h β κ)
    (hs : 2 ≤ d → MSWInput d (βc*J)) (ht : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    IsingRegion d h β βc := by
  have := (damped_iff d J h β κ hk).mpr hα
  exact relaxation_requires_region hd J h β βc hJ.le hβ hs
    ((finite_volume_equivalences J h β κ hd hJ.le hβ hk).1.mpr ht)

end
end IsingStability.Stopped.Weighted

/-! ## BathCorollary -/
/-! # Corollary 6.5 in the notation of the three target theorems

The last field is a transfer for any classical observable. The phase
classification is needed only to instantiate its premise. The first
two conclusions and the dynamical equivalences have no phase inputs. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀]

structure BathConclusions (d : ℕ) (J h β κ α : ℝ) : Prop where
  finite : ∀ (R b : ℕ) (hb : 2*R+3 ≤ b) (T : ℝ), 1 ≤ T → ∀ H : ℝ, 0 < H →
    (R : ℝ) = originalSlope d κ H * T →
    boxVol d R * (uTorus d b (by omega) J h β T + 6 * Real.exp (-T) +
      2 * Real.exp (-α*T)) ≤ 1/4 →
    CriterionConclusion d R J h β κ H T (originalThreshold d R κ H T)
  upgrade : HasPolyTime d (gibbsHalfTime d J h β κ) ↔ StableForAllBudgets d J h β κ
  dynamical : (GapRelaxation (uInfinity d J h β) ↔ HasPolyTime d (gibbsHalfTime d J h β κ)) ∧
    (HasPolyTime d (gibbsHalfTime d J h β κ) ↔ FixedRangeMixing d J h β κ)
  main : ∀ (βc : ℝ) (g : ℝ → ℝ),
    IsingStability.Stopped.FullTorusCharacterization d J h β βc κ g →
    FullTorusCharacterization d J h β βc κ g

theorem positive_bath {d : ℕ} (hd : 0 < d) (J h β κ : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hα : 0 < dephasingRate d J h β κ) :
    BathConclusions d J h β κ (dephasingRate d J h β κ) := by
  have := (damped_iff d J h β κ hk).mpr hα
  exact ⟨fun R _ hb T hT H hH =>
      finite_size_criterion hd R hb J h β κ hJ.le hβ hk T hT H hH,
    polylog_mixing_iff_stable hd J h β κ hJ.le hβ hk,
    finite_volume_equivalences J h β κ hd hJ.le hβ hk,
    fun βc => transfer_characterization hd J h β βc κ hJ hβ hk hα⟩

/-- Explicit real p, including both endpoints. No implicit physical input. -/
theorem corollary_65 {d : ℕ} (hd : 0 < d) (J h β κ p : ℝ)
    (hJ : 0 < J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hα : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) :
    @BathConclusions p ⟨p,rfl,hp,hp'⟩ d J h β κ (2*κ + 2*min p (1-p)*rateFloor d J h β) :=
  @positive_bath p ⟨p,rfl,hp,hp'⟩ d hd J h β κ hJ hβ hk hα

end
end IsingStability.Stopped.Weighted

/-! ## BathOffResonance -/
/-! # Off resonance the balanced estimates hold even for a pure bath -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀] {d : ℕ} (J h β κ : ℝ)
    (ha : bath.p = 1/2 ∨ Nonresonant d J h)
include ha

theorem size_iff_balanced {L : ℕ} (hl : 3 ≤ L) (H ε c : ℝ) :
    SizeEstimate d L J h β κ H ε c ↔
    IsingStability.Stopped.SizeEstimate d L J h β κ H ε c := by
  constructor <;> intro h' A inst P K dec hK hP
  · rw [← familyGen_eq_balanced J h β κ hl ha]
    exact h' A P K hK hP
  · rw [familyGen_eq_balanced J h β κ hl ha]
    exact h' A P K hK hP

theorem uniform_iff_balanced (H : ℝ) :
    UniformStability d J h β κ H ↔ IsingStability.Stopped.UniformStability d J h β κ H := by
  constructor <;> rintro ⟨e,c,he,hc,hs⟩ <;> refine ⟨e,c,he,hc,fun L hl ε he' he'' => ?_⟩
  · exact (size_iff_balanced J h β κ ha hl H ε c).mp (hs L hl ε he' he'')
  · exact (size_iff_balanced J h β κ ha hl H ε c).mpr (hs L hl ε he' he'')

theorem stable_iff_balanced :
    StableForAllBudgets d J h β κ ↔ IsingStability.Stopped.StableForAllBudgets d J h β κ :=
  ⟨fun h' H hH => (uniform_iff_balanced J h β κ ha H).mp (h' H hH),
   fun h' H hH => (uniform_iff_balanced J h β κ ha H).mpr (h' H hH)⟩

theorem range_iff_balanced :
    FixedRangeMixing d J h β κ ↔ IsingStability.Stopped.FixedRangeMixing d J h β κ := by
  constructor <;> intro h' r ν hr hv <;> obtain ⟨e,B,c,he,hB,hc,hs⟩ := h' r ν hr hv <;>
    refine ⟨e,B,c,he,hB,hc,?_⟩ <;> intro L hl ε he' he'' A inst P K dec hK hP hν
  · rw [← familyGen_eq_balanced J h β κ hl ha]
    exact hs L hl ε he' he'' A P K hK hP hν
  · rw [familyGen_eq_balanced J h β κ hl ha]
    exact hs L hl ε he' he'' A P K hK hP hν

theorem poly_iff_balanced :
    HasPolyTime d (gibbsHalfTime d J h β κ) ↔
    HasPolyTime d (IsingStability.Stopped.gibbsHalfTime d J h β κ) := by
  constructor <;> rintro ⟨a,q,ha',hq,hs⟩ <;> refine ⟨a,q,ha',hq,?_⟩ <;> intro L hl
  · rw [IsingStability.Stopped.gibbsHalfTime, ← referenceGen_eq_balanced J h β κ hl ha]
    exact hs L hl
  · rw [gibbsHalfTime, referenceGen_eq_balanced J h β κ hl ha]
    exact hs L hl

theorem balanced_conclusions (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    BathConclusions d J h β κ (IsingStability.Stopped.dephasingRate d J h β κ) := by
  have he := IsingStability.Stopped.finite_volume_equivalences J h β κ hd hJ hβ hk
  have ht := poly_iff_balanced J h β κ ha
  have hr := range_iff_balanced J h β κ ha
  have hs := stable_iff_balanced J h β κ ha
  refine ⟨?_,ht.trans ((IsingStability.Stopped.polylog_mixing_iff_stable hd J h β κ hJ hβ hk).trans hs.symm),
    ⟨he.1.trans ht.symm,ht.trans (he.2.trans hr.symm)⟩,?_⟩
  · intro R b hb T hT H hH hR htest
    have hu := IsingStability.Stopped.finite_size_criterion hd R hb J h β κ hJ hβ hk T hT H hH hR htest
    exact ⟨hu.positive,fun L hl ε h1 h2 =>
      (size_iff_balanced J h β κ ha (L := L) (by omega) H ε _).mpr (hu.large L hl ε h1 h2),
      (uniform_iff_balanced J h β κ ha H).mpr hu.uniform⟩
  · intro βc g hu
    exact ⟨hu.1, hu.2.1.trans ht.symm, ht.trans (hu.2.2.1.trans hr.symm),
      hr.trans (hu.2.2.2.trans hs.symm)⟩

end
end IsingStability.Stopped.Weighted
