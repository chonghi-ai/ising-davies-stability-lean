import BDMatrixAdj
import ClockSuffixExposure
import BDMatrixNorm
import ClockSuffixTV
import BDMatrixSpec
import ClockSuffixLaw
import BDMatrixEnergy
import ClockSuffixBound
import BDMatrixGibbs
import ClockSuffixUnique
import BDPinningDefs
import ClockSuffixMap
import BDPinningWeight
import ClockSuffixMerge
import BDPinning
import ClockSuffixLimit
import BDPoint
import ClockSuffixPast
import EntropyForm
import ClockSuffixExtension
import EntropyCalculus
import ClockSuffixFactor
import EntropyDensity
import ClockTripleLaw
import EntropyDissipation
import ClockTripleCut
import EntropyPinsker
import ClockTripleChain
import EntropyTV
import ClockTripleRefine
import FrozenThreshold
import RegionalDistance
import LatticeRows
import RegionalTimes
import PinningLSI
import RegionalComparison
import RegionalPoly
import Corollary73
import RegionalBridge
import RegionalInfluence
import BDTransfer
import Corollary82
import DecayStability
import LiteratureBD
import RegionalEndpoints

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.regionD
#print IsingStability.Stopped.maskCost
#print IsingStability.Stopped.maskRate
#print IsingStability.Stopped.restrictionLimit
#print IsingStability.Stopped.closedHit
#print IsingStability.Stopped.frozenQuarter
#print IsingStability.Stopped.regionHalf
#print IsingStability.Stopped.strictHalfTime
#print IsingStability.Stopped.logDelay
#print IsingStability.Stopped.regionLog
#print IsingStability.Stopped.RegionPoly
#print IsingStability.Stopped.FrozenPoly
#print IsingStability.Stopped.QuantumPoly
#print IsingStability.Stopped.StrictQuantumPoly
#print IsingStability.Stopped.AllRegionDecay
#print IsingStability.Stopped.FrozenLSI
#print IsingStability.Stopped.flatFlipForm
#print IsingStability.Stopped.frozenDirichlet
#print IsingStability.Stopped.bdMatrix
#print IsingStability.Stopped.bdPinLaw
#print IsingStability.Stopped.bdPinField
#print IsingStability.Stopped.LawLSI
#print IsingStability.Stopped.bdGamma
#print IsingStability.Stopped.BDInput
#print IsingStability.Stopped.BDRootInput
#print IsingStability.Stopped.ABFSummable
#print IsingStability.Stopped.LPSInput
#print IsingStability.Stopped.subcriticalGamma
#print IsingStability.Stopped.clockTail
#print IsingStability.Stopped.ClockSuffixLaw
#print IsingStability.Stopped.CompatiblePairs
#print IsingStability.Stopped.CompatibleTriples
#print IsingStability.Stopped.ClockPast.Coarsen
#check IsingStability.Stopped.bdAdj_symm
#check IsingStability.Stopped.bdAdj_row
#check IsingStability.Stopped.bdAdj_row_le
#check IsingStability.Stopped.bdAdj_quadratic
#check IsingStability.Stopped.suffix_step
#check IsingStability.Stopped.suffix_exposure_mean
#check IsingStability.Stopped.bdMatrix_hermitian
#check IsingStability.Stopped.bdMatrix_quadratic
#check IsingStability.Stopped.bdMatrix_interval
#check IsingStability.Stopped.bdMatrix_lower
#check IsingStability.Stopped.bdMatrix_admissible
#check IsingStability.Stopped.massVariation_nonneg
#check IsingStability.Stopped.massVariation_zero
#check IsingStability.Stopped.massTest_sum
#check IsingStability.Stopped.massVariation_test
#check IsingStability.Stopped.pushMass_nonneg
#check IsingStability.Stopped.massTest_push
#check IsingStability.Stopped.massVariation_ambiguity
#check IsingStability.Stopped.bd_eigen_rayleigh
#check IsingStability.Stopped.BDAdmissible.norm_le_one
#check IsingStability.Stopped.bdMatrix_spectrum
#check IsingStability.Stopped.ClockSuffixLaw.first
#check IsingStability.Stopped.ClockSuffixLaw.record
#check IsingStability.Stopped.ClockSuffixLaw.tv
#check IsingStability.Stopped.bd_induced_field
#check IsingStability.Stopped.bd_frozen_energy_shift
#check IsingStability.Stopped.bd_induced_quadratic
#check IsingStability.Stopped.suffixBad_bound
#check IsingStability.Stopped.bd_normalize_shift
#check IsingStability.Stopped.bd_spin_square
#check IsingStability.Stopped.bd_induced_exponent
#check IsingStability.Stopped.bdLaw_induced
#check IsingStability.Stopped.frozenGibbs_bd
#check IsingStability.Stopped.bdLaw_zero_field
#check IsingStability.Stopped.bd_temperature
#check IsingStability.Stopped.cube_suffix_tv
#check IsingStability.Stopped.cube_pair_tv
#check IsingStability.Stopped.compatible_pairs_eq
#check IsingStability.Stopped.compatible_pairs_unique
#check IsingStability.Stopped.bdRestrict_lift
#check IsingStability.Stopped.clockSuffix_exists
#check IsingStability.Stopped.ClockSuffixLaw.clip
#check IsingStability.Stopped.ClockSuffixLaw.mapPast
#check IsingStability.Stopped.bdAll_sum
#check IsingStability.Stopped.bd_full_energy
#check IsingStability.Stopped.bdPinLaw_penalty
#check IsingStability.Stopped.clockContinue_concat
#check IsingStability.Stopped.clockCutPast_convolution
#check IsingStability.Stopped.ClockSuffixLaw.merge
#check IsingStability.Stopped.bd_mismatch_zero
#check IsingStability.Stopped.bd_mismatch_pos
#check IsingStability.Stopped.bdPin_weight_limit
#check IsingStability.Stopped.bdPin_expectation
#check IsingStability.Stopped.clockSuffixBound_summable
#check IsingStability.Stopped.ClockSuffixLaw.le
#check IsingStability.Stopped.clockSuffix_push_limit
#check IsingStability.Stopped.clockSuffixLaw_limit
#check IsingStability.Stopped.frozenRate_complement
#check IsingStability.Stopped.frozenGibbs_pair
#check IsingStability.Stopped.frozenPinned_extend
#check IsingStability.Stopped.frozenPinned_floor
#check IsingStability.Stopped.frozenGibbs_floor
#check IsingStability.Stopped.ClockPast.next_count
#check IsingStability.Stopped.ClockPast.next_trans
#check IsingStability.Stopped.ClockPast.step_clip
#check IsingStability.Stopped.ClockPast.eq
#check IsingStability.Stopped.flatFlipForm_compare
#check IsingStability.Stopped.frozenDirichlet_comm
#check IsingStability.Stopped.frozenDirichlet_eq
#check IsingStability.Stopped.ClockPast.subsequence
#check IsingStability.Stopped.ClockPast.exists_step
#check IsingStability.Stopped.ClockPast.unique_step
#check IsingStability.Stopped.entropy_log_deriv
#check IsingStability.Stopped.entropy_mul_log_deriv
#check IsingStability.Stopped.entropy_mul_log_cont
#check IsingStability.Stopped.entropy_rising
#check IsingStability.Stopped.entropy_log_ratio
#check IsingStability.Stopped.entropy_sqrt_ordered
#check IsingStability.Stopped.entropy_sqrt_bound
#check IsingStability.Stopped.ClockPast.Factor.lift_square
#check IsingStability.Stopped.ClockPast.Factor.transport
#check IsingStability.Stopped.ClockPast.drop_square
#check IsingStability.Stopped.ClockPast.drop_compatible
#check IsingStability.Stopped.frozenDensity_mul
#check IsingStability.Stopped.frozenDensity_mass
#check IsingStability.Stopped.frozenDensity_pos
#check IsingStability.Stopped.frozenDensity_forward
#check IsingStability.Stopped.frozenDensity_deriv
#check IsingStability.Stopped.frozenEntropy_cont
#check IsingStability.Stopped.frozenEntropy_zero
#check IsingStability.Stopped.entropy_sum_deriv
#check IsingStability.Stopped.frozenEntropy_deriv
#check IsingStability.Stopped.CompatiblePairs.as_step
#check IsingStability.Stopped.CompatibleTriples.as_step
#check IsingStability.Stopped.compatible_triples_unique
#check IsingStability.Stopped.CompatibleTriples.first
#check IsingStability.Stopped.frozenDirichlet_log
#check IsingStability.Stopped.frozenEntropy_dissipation
#check IsingStability.Stopped.entropy_integrating_factor
#check IsingStability.Stopped.frozenEntropy_decay
#check IsingStability.Stopped.CompatibleTriples.left
#check IsingStability.Stopped.CompatibleTriples.right
#check IsingStability.Stopped.CompatibleTriples.assoc
#check IsingStability.Stopped.CompatibleTriples.refinement
#check IsingStability.Stopped.uInfinity_three_times
#check IsingStability.Stopped.entLine_deriv
#check IsingStability.Stopped.entLine_pos
#check IsingStability.Stopped.entSlope_deriv
#check IsingStability.Stopped.entCurve_deriv
#check IsingStability.Stopped.entCurvature_bound
#check IsingStability.Stopped.entSlope_bound
#check IsingStability.Stopped.entCurve_bound
#check IsingStability.Stopped.entropy_pinsker
#check IsingStability.Stopped.ClockPast.advance_fst
#check IsingStability.Stopped.frozenTV_pinsker
#check IsingStability.Stopped.frozenEntropy_start
#check IsingStability.Stopped.frozenTV_of_LSI
#check IsingStability.Stopped.ClockPast.Coarsen.pushforward
#check IsingStability.Stopped.frozen_row_weighted
#check IsingStability.Stopped.frozen_row_mono
#check IsingStability.Stopped.frozen_row_product
#check IsingStability.Stopped.frozenWorst_mono
#check IsingStability.Stopped.frozenWorst_product
#check IsingStability.Stopped.frozenWorst_double
#check IsingStability.Stopped.maskCost_bounds
#check IsingStability.Stopped.maskRate_pos
#check IsingStability.Stopped.restriction_limit
#check IsingStability.Stopped.restriction_projection
#check IsingStability.Stopped.regionD_bounds
#check IsingStability.Stopped.regionD_mono
#check IsingStability.Stopped.regionD_limit
#check IsingStability.Stopped.latticeTarget_iff
#check IsingStability.Stopped.periodised_sum
#check IsingStability.Stopped.bdRow_le_lattice
#check IsingStability.Stopped.closedHit_le_iff
#check IsingStability.Stopped.frozenTV_continuous
#check IsingStability.Stopped.frozenWorst_le_iff
#check IsingStability.Stopped.frozenQuarter_le
#check IsingStability.Stopped.regionHalf_le
#check IsingStability.Stopped.flipSquare_restrict
#check IsingStability.Stopped.bdPin_transfer
#check IsingStability.Stopped.logDelay_nonneg
#check IsingStability.Stopped.logDelay_quarter
#check IsingStability.Stopped.regionD_half_of_quarter
#check IsingStability.Stopped.regional_time_comparison
#check IsingStability.Stopped.strict_region_sandwich
#check IsingStability.Stopped.regionLog_ge_one
#check IsingStability.Stopped.regionLog_of_pos
#check IsingStability.Stopped.logDelay_uniform
#check IsingStability.Stopped.frozenPoly_iff
#check IsingStability.Stopped.regional_strict_iff
#check IsingStability.Stopped.corollary_73
#check IsingStability.Stopped.corollary_73_strict
#check IsingStability.Stopped.regionLog_ball
#check IsingStability.Stopped.limitTimeBound_iff_regionD
#check IsingStability.Stopped.uniform_restrictions_iff_frozen
#check IsingStability.Stopped.weighted_stability_of_frozen_balls
#check IsingStability.Stopped.decay_combine
#check IsingStability.Stopped.regional_influence_bound
#check IsingStability.Stopped.regional_influence_zero_bath
#check IsingStability.Stopped.direct_82
#check IsingStability.Stopped.zero_beta_82
#check IsingStability.Stopped.subcriticalGamma_pos
#check IsingStability.Stopped.subcritical_LSI
#check IsingStability.Stopped.subcritical_frozen_TV
#check IsingStability.Stopped.subcritical_region_bound
#check IsingStability.Stopped.subcritical_82
#check IsingStability.Stopped.corollary_82
#check IsingStability.Stopped.logDelay_linear
#check IsingStability.Stopped.AllRegionDecay.logarithmic
#check IsingStability.Stopped.AllRegionDecay.frozen
#check IsingStability.Stopped.AllRegionDecay.stability
#check IsingStability.Stopped.flipSquare_abs
#check IsingStability.Stopped.BDRootInput.toBD
#check IsingStability.Stopped.inactive_quarter
#check IsingStability.Stopped.inactive_zero_bath_times
#check IsingStability.Stopped.singleton_times

section
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
    (hd : 0 < d) (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)

example (hq : frozenWorst J h β A s ≤ 1/4) (hu : 2*s ≤ t) :
    frozenWorst J h β A t ≤ 1/8 := frozenWorst_double J h β A hl s t hs hq hu

example : frozenQuarter J h β A ≤ t ↔ 0 ≤ t ∧ frozenWorst J h β A t ≤ 1/4 :=
  frozenQuarter_le J h β A hl t

example : regionHalf J h β κ A ≤ t ↔ 0 ≤ t ∧ regionD J h β κ A t ≤ 1/2 :=
  regionHalf_le J h β κ A hl hJ hb hk t

example : frozenQuarter J h β A ≤ regionHalf J h β κ A ∧
    regionHalf J h β κ A ≤ max (2*frozenQuarter J h β A)
      (logDelay (maskCost κ A) (maskRate d J h β κ)) :=
  regional_time_comparison J h β κ A hl hJ hb hk

example (ha : activeSites A = ∅) : frozenQuarter J h β A = 0 :=
  inactive_quarter J h β A hl ha

example (ha : activeSites A = ∅) : regionHalf J h β 0 A = 0 ∧
    strictHalfTime (regionD J h β 0 A) = 0 :=
  inactive_zero_bath_times J h β A hl hJ hb ha

example (hp : 0 < κ) (ha : A.card = 1) :
    strictHalfTime (regionD J h β κ A) = Real.log 2 / (2*κ) ∧
    regionD J h β κ A (Real.log 2 / (2*κ)) = 1/2 :=
  (singleton_times J h β κ A hl hJ hb hd ha hp).2

example (F : RegionClass d) : QuantumPoly F J h β κ ↔ FrozenPoly F J h β :=
  corollary_73 F J h β κ hJ hb hk

example (F : RegionClass d) : StrictQuantumPoly F J h β κ ↔ FrozenPoly F J h β :=
  corollary_73_strict F J h β κ hJ hb hk

example : regionD J h β 0 A t ≤ 5 * (activeSites A).card *
      Real.exp (-min (rateFloor d J h β) (influenceRate d J h β)*t) :=
  regional_influence_zero_bath J h β A hJ hb hl t ht

example (hr : 0 < influenceRate d J h β) : AllRegionDecay d J h β κ :=
  direct_82 J h β κ hJ hb hk d hr

example : AllRegionDecay d J h 0 κ := zero_beta_82 J h κ hJ hk d

example (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (γ : ℝ)
    (hp : ∀ n, LawLSI (bdPinLaw J h β I τ n) γ) : FrozenLSI J h β I τ γ :=
  bdPin_transfer J h β I τ hJ.le γ hp

variable (hp : 0 < β) (C : (Fin d → ℤ) → ℝ)
    (habf : ABFSummable C) (hlps : LPSInput d J β C) (hbd : BDInput)

example (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) :
    FrozenLSI J h β I τ (subcriticalGamma d J β C) :=
  subcritical_LSI J h β I τ hl hJ.le hp C habf hlps hbd

example : frozenWorst J h β A t ≤
    Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
    Real.exp (-(rateFloor d J h β * subcriticalGamma d J β C) * t) :=
  subcritical_frozen_TV J h β A hJ hp C habf hlps hbd hl t ht

example : AllRegionDecay d J h β κ :=
  subcritical_82 J h β κ hJ hp hk C habf hlps hbd

example (βc : WithTop ℝ) (hsub : (β : WithTop ℝ) < βc)
    (corr : ℝ → (Fin d → ℤ) → ℝ)
    (abf : ∀ b : ℝ, 0 < b → (b : WithTop ℝ) < βc → ABFSummable (corr b))
    (lps : 0 < d → ∀ b : ℝ, 0 < b → (b : WithTop ℝ) < βc → LPSInput d J b (corr b)) :
    AllRegionDecay d J h β κ :=
  corollary_82 J h β κ hJ hk hd hb βc hsub corr abf lps hbd

example (hD : AllRegionDecay d J h β κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ L, 3 ≤ L → ∀ A : Finset (TorusSite d L),
       regionHalf J h β κ A ≤ K * regionLog A.card :=
  hD.logarithmic hJ hb hk

example : StableForAllBudgets d J h β κ :=
  (subcritical_82 J h β κ hJ hp hk C habf hlps hbd).stability hJ hb hk hd
end


example (h : BDRootInput) : BDInput := h.toBD
example {d : ℕ} (J h β κ : ℝ) (hJ : 0 < J) (hb : 0 < β) (hk : 0 ≤ κ)
    (C : (Fin d → ℤ) → ℝ) (hf : ABFSummable C) (hl : LPSInput d J β C)
    (H : BDRootInput) : AllRegionDecay d J h β κ :=
  subcritical_82 J h β κ hJ hb hk C hf hl H.toBD


section
open scoped Matrix.Norms.L2Operator
variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
    (hl : 3 ≤ L) (hJ : 0 ≤ J)

example (x : ↥I → ℝ) : |x ⬝ᵥ (bdAdj I).mulVec x| ≤ (2 * d : ℝ) * (x ⬝ᵥ x) :=
  bdAdj_quadratic I hl x

example : BDAdmissible (bdMatrix J I) := bdMatrix_admissible J I hl hJ

example : (bdMatrix J I).PosDef ∧ ‖bdMatrix J I‖ ≤ 1 :=
  ⟨(bdMatrix_admissible J I hl hJ).positive,(bdMatrix_admissible J I hl hJ).norm_le_one⟩

example : spectrum ℝ (bdMatrix J I) ⊆ Set.Icc (1+4*d*J)⁻¹ 1 :=
  bdMatrix_spectrum J I hl hJ

example : (bdMatrix J I - (1+4*d*J)⁻¹ • (1 : Matrix ↥I ↥I ℝ)).PosSemidef :=
  bdMatrix_lower J I hl hJ

example (i : ↥I) : bdExternal J h β I τ i = β * (h+J*frozenField I τ i) := rfl

example : frozenGibbs J h β I τ =
    bdLaw (bdMatrix J I) ((1+4*d*J)*β) (bdExternal J h β I τ) :=
  frozenGibbs_bd J h β I τ hl hJ

example (s : ℝ) (hs : s ∈ Set.Icc 0 ((1+4*d*J)*β)) :
    bdLaw (bdMatrix J I) s 0 = inducedZeroLaw J I (s/(1+4*d*J)) ∧
      s/(1+4*d*J) ∈ Set.Icc 0 β :=
  ⟨bdLaw_zero_field J I hJ s,bd_temperature J β hJ hs⟩

example (hb : 0 ≤ β) (x : Spin ↥I) (s : Finset ↥I) :
    rateFloor d J h β ^ s.card ≤ ∑ y, frozenPinned J h β I τ x s y :=
  frozenPinned_floor J h β I τ hl hJ hb x s

example (hb : 0 ≤ β) (x : Spin ↥I) :
    rateFloor d J h β ^ I.card ≤ frozenGibbs J h β I τ x :=
  frozenGibbs_floor J h β I τ hl hJ hb x

example (n : ℕ) : bdPinLaw J h β I τ n = bdNormalize (bdPenalized J h β I τ n) :=
  bdPinLaw_penalty J h β I τ hJ n

example (F : Spin ↥I → ℝ) :
    Tendsto (fun n : ℕ => ∑ x, bdPinLaw J h β I τ n x * F (bdRestrict I x))
      atTop (𝓝 (∑ y, frozenGibbs J h β I τ y * F y)) :=
  bdPin_expectation J h β I τ hJ F
end


section
variable {d L : ℕ} (J h β γ : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hg : 0 < γ)
    (hls : FrozenLSI J h β I τ γ) (x : Spin ↥I)
    (hmin : rateFloor d J h β ^ I.card ≤ frozenGibbs J h β I τ x) (t : ℝ) (ht : 0 ≤ t)

include hl hJ hb in
example (F : Spin ↥I → ℝ) : rateFloor d J h β * flatFlipForm J h β I τ F ≤
    frozenDirichlet J h β I τ F F := flatFlipForm_compare J h β I τ hl hJ hb F

include hl in
example (ht' : 0 < t) :
    let f := frozenDensity J h β I τ x t
    HasDerivAt (frozenEntropy J h β I τ x)
      (-frozenDirichlet J h β I τ f (fun y => Real.log (f y))) t :=
  frozenEntropy_deriv J h β I τ hl x t ht'

include hl hJ hb hls ht in
example : frozenEntropy J h β I τ x t ≤ Real.log (1 / frozenGibbs J h β I τ x) *
    Real.exp (-(2 * (rateFloor d J h β * γ))*t) :=
  frozenEntropy_decay J h β I τ hl hJ hb γ hls x t ht

include ht in
example : frozenTV J h β I τ t x ^ 2 ≤ frozenEntropy J h β I τ x t / 2 :=
  frozenTV_pinsker J h β I τ x t ht

include hl hJ hb hg hls hmin ht in
example : frozenTV J h β I τ t x ≤ Real.sqrt ((I.card : ℝ) *
    Real.log (1 / rateFloor d J h β) / 2) * Real.exp (-(rateFloor d J h β * γ) * t) :=
  frozenTV_of_LSI J h β I τ hl hJ hb γ hg hls x hmin t ht

example (i j : ↥(bdAll d L)) (z : Fin d → ℤ) : latticeTarget hl i z = j ↔
    ∀ k, Int.ModEq (L:ℤ) (z k) (((j.val k).val : ℤ) - (i.val k).val) :=
  latticeTarget_iff hl i j z

include hl in
example (C : (Fin d → ℤ) → ℝ) (habf : ABFSummable C) (hlps : LPSInput d J β C)
    (i : ↥(bdAll d L)) : bdRow (inducedZeroLaw J (bdAll d L) β) i ≤ ∑' z, C z :=
  bdRow_le_lattice J β C habf hlps hl i

include hb in
example (κ : ℝ) (hJ' : 0 < J) (hk : 0 ≤ κ) : UniformRestrictionMixing d J h β κ ↔
    ∃ R₀ : ℝ, 0 < R₀ ∧ FrozenPoly (ballClass d R₀) J h β :=
  uniform_restrictions_iff_frozen J h β κ hJ' hb hk

include hb in
example (κ R₀ : ℝ) (hd : 0 < d) (hJ' : 0 < J) (hk : 0 ≤ κ)
    (hR : 0 < R₀) (hF : FrozenPoly (ballClass d R₀) J h β) :
    StableForAllBudgets d J h β κ :=
  weighted_stability_of_frozen_balls J h β κ hJ' hb hk hd hR hF
end


section
variable {d R S m : ℕ} {J h β t u v y : ℝ} {q : CubeLaws d J h β}
    {a c e : CubePairLaws d J h β} {b : CubeTripleLaws d J h β}

example (hd : 0 < d) (hu : 0 ≤ u) (hRS : R ≤ S)
    (hq : CompatibleCubes d J h β t y q)
    (ha : CubePairLaw d S J h β u (q S) (a S))
    (hc : CubePairLaw d S J h β u (q S) (c S))
    (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ S+1) :
    massVariation (clockPairClip _ (clockInclude d hRS) (a S))
      (clockPairClip _ (clockInclude d hRS) (c S)) ≤ clockTail d R m u :=
  cube_pair_tv hd hu hRS (hq.1 S) ha hc m hm hbuf

example (hd : 0 < d) (hu : 0 ≤ u) (hq : CompatibleCubes d J h β t y q) :
    ∃! w, CompatiblePairs d J h β u q w :=
  compatible_pairs_unique hd hu hq

example (hd : 0 < d) (hq : CompatibleCubes d J h β t y q) :
    ∃! w, CompatiblePairs d J h β 0 q w :=
  compatible_pairs_unique hd le_rfl hq

example (hd : 0 < d) (hv : 0 ≤ v) (H : ClockPast d J h β) :
    ∃! w, H.Compatible v w := H.unique_step hd hv

example (hd : 0 < d) (hv : 0 ≤ v) (hq : CompatibleCubes d J h β t y q)
    (ha : CompatiblePairs d J h β u q a) :
    ∃! w, CompatibleTriples d J h β v a w :=
  compatible_triples_unique hd hv hq ha

example (hv : 0 ≤ v) (hb : CompatibleTriples d J h β v a b) :
    pushMass Prod.fst (b R) = a R := hb.first hv R

example (hb : CompatibleTriples d J h β v a b) :
    clockMergedCubes (clockLeftCubes b) = clockMergedCubes (clockRightCubes b) := hb.assoc

example (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : CompatibleCubes d J h β t y q)
    (ha : CompatiblePairs d J h β u q a) (hb : CompatibleTriples d J h β v a b)
    (hc : CompatiblePairs d J h β v (clockMergedCubes a) c)
    (he : CompatiblePairs d J h β (u+v) q e) :
    clockLeftCubes b = c ∧ clockRightCubes b = e :=
  hb.refinement hd hu hv hq ha hc he

example (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ Q A B, CompatibleCubes d J h β t (uInfinity d J h β t) Q ∧
      CompatiblePairs d J h β u Q A ∧ CompatibleTriples d J h β v A B ∧
      CompatibleCubes d J h β (t+u) (uInfinity d J h β (t+u)) (clockMergedCubes A) ∧
      CompatibleCubes d J h β (t+u+v) (uInfinity d J h β (t+u+v))
        (clockMergedCubes (clockLeftCubes B)) :=
  uInfinity_three_times hd J h β hJ hβ t u v ht hu hv

end

section
variable {d : ℕ} {J h β : ℝ} {t u : ClockPast.Span} {l r : List ClockPast.Span}

example (H : ClockPast d J h β) (R : ℕ) :
    pushMass (Prod.fst : H.Next R → H.Atom R) ((H.advance t).mass R) = H.mass R :=
  H.advance_fst t R

example (p : ClockPast.Coarsen t l u r) (hd : 0 < d) (R : ℕ) :
    pushMass ((p.factor hd J h β).read R) (((ClockPast.initial d J h β t).chain l).mass R) =
      ((ClockPast.initial d J h β u).chain r).mass R :=
  (p.factor hd J h β).push R

example (p : ClockPast.Coarsen t l u r) (hd : 0 < d) (R S : ℕ) (hRS : R ≤ S) :
    (p.factor hd J h β).read R ∘ ((ClockPast.initial d J h β t).chain l).clip R S hRS =
      ((ClockPast.initial d J h β u).chain r).clip R S hRS ∘ (p.factor hd J h β).read S :=
  (p.factor hd J h β).square R S hRS

end


