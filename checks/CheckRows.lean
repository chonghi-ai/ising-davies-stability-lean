import BD29Rows
import BD29Pin
import BD29Decay
import Rows29Defs
import Rows29Move
import Rows29Orient
import Sharp29Defs
import Ghost29Shape
import Ghost29Inner
import Sharp29Base
import Ghost29Exits
import Ghost29
import Rows29Edges
import Rows29Cut
import Rows29Sum
import Sharp29Four
import Sharp29Weight
import Sharp29Expand
import Sharp29Zone
import Rows29Bound
import Rows29Cube
import Rows29Criterion
import Sharp29Calc
import Sharp29Factor
import Sharp29Integrate
import Sharp29Finish
import Sharp29Parts
import Sharp29Slice
import Sharp29Pivotal
import Sharp29Cov
import Rows29Equiv
import Rows29Decay
import Sharp29Disintegrate
import Sharp29Derivative
import Sharp29
import Rate29Improve
import Rows29Local
import Rows29Power
import Rows29Sharp
import Sharp29Scale
import Sharp29Critical
import Rows29Corollary
import Rows29Torus
import Rows29Uniform

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Susc.Free.SL.phi
#print IsingStability.Stopped.Susc.Free.SL.test
#print IsingStability.Stopped.Susc.Free.SL.exits
#print IsingStability.Stopped.Susc.Free.SL.row
#print IsingStability.Stopped.Susc.Free.SL.price
#print IsingStability.Stopped.Susc.Free.SL.Contracting
#print IsingStability.Stopped.Susc.Free.SL.ChiBound
#print IsingStability.Stopped.Susc.Free.SL.SparseChi
#print IsingStability.Stopped.Susc.Free.SL.FK.cost
#print IsingStability.Stopped.Susc.Free.SL.FK.sep
#print IsingStability.Stopped.Susc.Free.SL.FK.AllCuts
#print IsingStability.Stopped.BDInput
#print IsingStability.Stopped.bdGamma
#print IsingStability.Stopped.rowGamma
#check IsingStability.Stopped.bdUniv_prob
#check IsingStability.Stopped.bdUniv_zero
#check IsingStability.Stopped.bdUniv_pair
#check IsingStability.Stopped.bdUniv_row
#check IsingStability.Stopped.bdLaw_row
#check IsingStability.Stopped.bdLaw_row_iff
#check IsingStability.Stopped.rowGamma_pos
#check IsingStability.Stopped.row_pin_LSI
#check IsingStability.Stopped.row_frozen_LSI
#check IsingStability.Stopped.row_entropy
#check IsingStability.Stopped.row_TV
#check IsingStability.Stopped.row_worst
#check IsingStability.Stopped.row_region
#check IsingStability.Stopped.rowCost_pos
#check IsingStability.Stopped.maskCost_le_rowCost
#check IsingStability.Stopped.row_region_linear
#check IsingStability.Stopped.rows_decay_pos
#check IsingStability.Stopped.rows_decay
#check IsingStability.Stopped.rows_decay_or_zero
#check IsingStability.Stopped.Susc.Free.SL.phi_nonneg
#check IsingStability.Stopped.Susc.Free.SL.move_inside
#check IsingStability.Stopped.Susc.Free.SL.step_mem
#check IsingStability.Stopped.Susc.Free.SL.induced_step
#check IsingStability.Stopped.Susc.Free.SL.mem_halfEdges
#check IsingStability.Stopped.Susc.Free.SL.flip_ahead
#check IsingStability.Stopped.Susc.Free.SL.half_corr
#check IsingStability.Stopped.Susc.Free.SL.FK.no_low
#check IsingStability.Stopped.Susc.Free.SL.ghostShape_sub
#check IsingStability.Stopped.Susc.Free.SL.ghostShape_mem
#check IsingStability.Stopped.Susc.Free.SL.ghostShape_tip
#check IsingStability.Stopped.Susc.Free.SL.shapeDirs_mem
#check IsingStability.Stopped.Susc.Free.SL.shape_inner
#check IsingStability.Stopped.Susc.Free.SL.shape_half
#check IsingStability.Stopped.Susc.Free.SL.shapeIncl_inj
#check IsingStability.Stopped.Susc.Free.SL.shape_field
#check IsingStability.Stopped.Susc.Free.SL.ghost_inner_free
#check IsingStability.Stopped.Susc.Free.SL.FK.sgn_sign
#check IsingStability.Stopped.Susc.Free.SL.FK.sgn_one
#check IsingStability.Stopped.Susc.Free.SL.FK.sgn_neg
#check IsingStability.Stopped.Susc.Free.SL.FK.link_nn
#check IsingStability.Stopped.Susc.Free.SL.FK.link_mono
#check IsingStability.Stopped.Susc.Free.SL.FK.cnt_pos
#check IsingStability.Stopped.Susc.Free.SL.FK.spin_constant
#check IsingStability.Stopped.Susc.Free.SL.FK.spin_zero
#check IsingStability.Stopped.Susc.Free.SL.FK.spin_nonneg
#check IsingStability.Stopped.Susc.Free.SL.FK.spin_pair
#check IsingStability.Stopped.Susc.Free.SL.revLabel_p
#check IsingStability.Stopped.Susc.Free.SL.revLabel_q
#check IsingStability.Stopped.Susc.Free.SL.ghost_orient
#check IsingStability.Stopped.Susc.Free.SL.ghost_cost
#check IsingStability.Stopped.Susc.Free.SL.ghost_phi_eq
#check IsingStability.Stopped.Susc.Free.SL.ghost_to_phi
#check IsingStability.Stopped.Susc.Free.SL.ghost_low_phi
#check IsingStability.Stopped.Susc.Free.SL.mem_withinEdges
#check IsingStability.Stopped.Susc.Free.SL.within_image
#check IsingStability.Stopped.Susc.Free.SL.within_pair
#check IsingStability.Stopped.Susc.Free.SL.periodic_half
#check IsingStability.Stopped.Susc.Free.SL.within_half
#check IsingStability.Stopped.Susc.Free.SL.sum_exits
#check IsingStability.Stopped.Susc.Free.SL.torus_cut
#check IsingStability.Stopped.Susc.Free.SL.pair_shift
#check IsingStability.Stopped.Susc.Free.SL.row_top
#check IsingStability.Stopped.Susc.Free.SL.row_nn
#check IsingStability.Stopped.Susc.Free.SL.row_cut
#check IsingStability.Stopped.Susc.Free.SL.price_place
#check IsingStability.Stopped.Susc.Free.SL.FK.cross_sum
#check IsingStability.Stopped.Susc.Free.SL.FK.compress
#check IsingStability.Stopped.Susc.Free.SL.FK.four
#check IsingStability.Stopped.Susc.Free.SL.FK.assoc
#check IsingStability.Stopped.Susc.Free.SL.FK.wt_nn
#check IsingStability.Stopped.Susc.Free.SL.FK.cnt_insert
#check IsingStability.Stopped.Susc.Free.SL.FK.cnt_mono_factor
#check IsingStability.Stopped.Susc.Free.SL.FK.wt_super
#check IsingStability.Stopped.Susc.Free.SL.FK.act_nn
#check IsingStability.Stopped.Susc.Free.SL.FK.exp_step
#check IsingStability.Stopped.Susc.Free.SL.FK.exp_sum
#check IsingStability.Stopped.Susc.Free.SL.FK.obs_eq
#check IsingStability.Stopped.Susc.Free.SL.FK.norm_eq
#check IsingStability.Stopped.Susc.Free.SL.FK.mass_pos
#check IsingStability.Stopped.Susc.Free.SL.FK.link_eq
#check IsingStability.Stopped.Susc.Free.SL.FK.zone_mem
#check IsingStability.Stopped.Susc.Free.SL.FK.zone_ex
#check IsingStability.Stopped.Susc.Free.SL.FK.zone_respect
#check IsingStability.Stopped.Susc.Free.SL.FK.zone_union
#check IsingStability.Stopped.Susc.Free.SL.FK.zone_outside
#check IsingStability.Stopped.Susc.Free.SL.row_large
#check IsingStability.Stopped.Susc.Free.SL.row_small
#check IsingStability.Stopped.Susc.Free.SL.row_all
#check IsingStability.Stopped.Susc.Free.SL.chi_row
#check IsingStability.Stopped.Susc.Free.SL.chi_all
#check IsingStability.Stopped.Susc.Free.SL.face_cost
#check IsingStability.Stopped.Susc.Free.SL.phi_test
#check IsingStability.Stopped.Susc.Free.SL.test_flux
#check IsingStability.Stopped.Susc.Free.SL.test_zero
#check IsingStability.Stopped.Susc.Free.SL.test_eventual
#check IsingStability.Stopped.Susc.Free.SL.shell_bound
#check IsingStability.Stopped.Susc.Free.SL.row_limit
#check IsingStability.Stopped.Susc.Free.SL.block_limit
#check IsingStability.Stopped.Susc.Free.SL.summable_sparse
#check IsingStability.Stopped.Susc.Free.SL.sum_sparse
#check IsingStability.Stopped.Susc.Free.SL.FK.obs_deriv
#check IsingStability.Stopped.Susc.Free.SL.FK.ratio_deriv
#check IsingStability.Stopped.Susc.Free.SL.FK.corr_deriv
#check IsingStability.Stopped.Susc.Free.SL.FK.link_union
#check IsingStability.Stopped.Susc.Free.SL.FK.cnt_union
#check IsingStability.Stopped.Susc.Free.SL.FK.wt_union
#check IsingStability.Stopped.Susc.Free.SL.FK.corr_coupling
#check IsingStability.Stopped.Susc.Free.SL.FK.cost_coupling
#check IsingStability.Stopped.Susc.Free.SL.FK.sep_coupling
#check IsingStability.Stopped.Susc.Free.SL.FK.corr_continuous
#check IsingStability.Stopped.Susc.Free.SL.FK.integrated_sep
#check IsingStability.Stopped.Susc.Free.SL.FK.ordered_lower
#check IsingStability.Stopped.Susc.Free.SL.FK.from_derivative
#check IsingStability.Stopped.Susc.Free.SL.FK.split_subsets
#check IsingStability.Stopped.Susc.Free.SL.FK.conditional
#check IsingStability.Stopped.Susc.Free.SL.FK.pivotal
#check IsingStability.Stopped.Susc.Free.SL.FK.quad
#check IsingStability.Stopped.Susc.Free.SL.FK.linked
#check IsingStability.Stopped.Susc.Free.SL.FK.covariance
#check IsingStability.Stopped.Susc.Free.SL.chi_of_shape
#check IsingStability.Stopped.Susc.Free.SL.sparse_of_bound
#check IsingStability.Stopped.Susc.Free.SL.summable_of_sparse
#check IsingStability.Stopped.Susc.Free.SL.shape_of_test
#check IsingStability.Stopped.Susc.Free.SL.summable_of_shape
#check IsingStability.Stopped.Susc.Free.SL.iff_test
#check IsingStability.Stopped.Susc.Free.SL.iff_chi
#check IsingStability.Stopped.Susc.Free.SL.iff_sparse
#check IsingStability.Stopped.Susc.Free.SL.decay_of_test
#check IsingStability.Stopped.Susc.Free.SL.decay_of_sum
#check IsingStability.Stopped.Susc.Free.SL.decay_of_shape
#check IsingStability.Stopped.Susc.Free.SL.decay_of_sparse
#check IsingStability.Stopped.Susc.Free.SL.shell_LSI
#check IsingStability.Stopped.Susc.Free.SL.shell_TV
#check IsingStability.Stopped.Susc.Free.SL.FK.fiber_sum
#check IsingStability.Stopped.Susc.Free.SL.FK.fiber_link
#check IsingStability.Stopped.Susc.Free.SL.FK.fiber_single
#check IsingStability.Stopped.Susc.Free.SL.FK.fiber_bonus
#check IsingStability.Stopped.Susc.Free.SL.FK.bonus_total
#check IsingStability.Stopped.Susc.Free.SL.FK.derivative
#check IsingStability.Stopped.Susc.Free.SL.FK.derivative_sep
#check IsingStability.Stopped.Susc.Free.SL.FK.ordered_from_sep
#check IsingStability.Stopped.Susc.Free.SL.FK.sharp
#check IsingStability.Stopped.Susc.Rate.log_extra29
#check IsingStability.Stopped.Susc.Rate.sharp_log29
#check IsingStability.Stopped.Susc.Rate.small_scale29
#check IsingStability.Stopped.Susc.Rate.all_sides29
#check IsingStability.Stopped.Susc.Rate.full_gap29
#check IsingStability.Stopped.Susc.Rate.full_time29
#check IsingStability.Stopped.Susc.Rate.full_distance29
#check IsingStability.Stopped.Susc.Rate.full_error29
#check IsingStability.Stopped.Susc.Free.SL.shift_pair
#check IsingStability.Stopped.Susc.Free.SL.place_depth
#check IsingStability.Stopped.Susc.Free.SL.place_lower
#check IsingStability.Stopped.Susc.Free.SL.shift_depth
#check IsingStability.Stopped.Susc.Free.SL.pair_power
#check IsingStability.Stopped.Susc.Free.SL.free_power
#check IsingStability.Stopped.Susc.Free.SL.below_shape
#check IsingStability.Stopped.Susc.Free.SL.below_sum
#check IsingStability.Stopped.Susc.Free.SL.below_test
#check IsingStability.Stopped.Susc.Free.SL.phase_sum
#check IsingStability.Stopped.Susc.Free.SL.phase_shape
#check IsingStability.Stopped.Susc.Free.SL.phase_test
#check IsingStability.Stopped.Susc.Free.SL.phase_chi
#check IsingStability.Stopped.Susc.Free.SL.phase_sparse
#check IsingStability.Stopped.Susc.Free.SL.chi_diverges
#check IsingStability.Stopped.Susc.Free.SL.FK.scaled
#check IsingStability.Stopped.Susc.Free.SL.FK.scaled_order
#check IsingStability.Stopped.Susc.Free.SL.FK.cheap
#check IsingStability.Stopped.Susc.Free.SL.FK.cut_threshold
#check IsingStability.Stopped.Susc.Free.SL.FK.critical_cuts
#check IsingStability.Stopped.Susc.Free.SL.FK.critical_exponential
#check IsingStability.Stopped.Susc.Free.SL.corollary82
#check IsingStability.Stopped.Susc.Free.SL.subcritical_stability
#check IsingStability.Stopped.Susc.Free.SL.zero_phase_iff
#check IsingStability.Stopped.Susc.Free.SL.subcritical_gap
#check IsingStability.Stopped.Susc.Free.SL.below_geometric
#check IsingStability.Stopped.Susc.Free.SL.chain82
#check IsingStability.Stopped.Susc.Free.SL.sharp82
#check IsingStability.Stopped.Susc.Free.SL.weighted_below
#check IsingStability.Stopped.Susc.Free.SL.split_torus
#check IsingStability.Stopped.Susc.Free.SL.real_torus
#check IsingStability.Stopped.Susc.Free.SL.pair_all
#check IsingStability.Stopped.Susc.Free.SL.geometric
#check IsingStability.Stopped.Susc.Free.SL.phase_vanishing
#check IsingStability.Stopped.Susc.Free.SL.shell_fail

section
open IsingStability.Stopped.Susc IsingStability.Stopped.Susc.Free IsingStability.Stopped.Susc.Free.SL
variable {d L r : ℕ} {S : Finset (PhaseSite d)} {J h β κ X K : ℝ} (hl : 3 ≤ L) (hK : 0 ≤ K)
    (hr : 2*r+1 < L) (hp : S ⊆ cube d r) (h0 : 0 ∈ S)
    (a b : TorusSite d L) (A : Finset (TorusSite d L))
    (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (hβ : ENNReal.ofReal β < criticalBeta d J)
example (ha : a ∈ A) (he : b ∉ A) :
    pair K (periodic d L) a b ≤ ∑ e ∈ exits A,
      Real.tanh K * pair K (withinEdges A) a e.1 * pair K (periodic d L) e.2 b :=
  torus_cut hl hK A a b ha he
example (ha : a ∈ A) : (1 - price A K a) * row K a ≤ A.card := row_cut hl hK A a ha
example : price (S.image (place r hl)) K (place r hl 0) = phi S K := price_place hl hr hp h0 K
example : (1 - phi S K) * row K a ≤ S.card := row_large hl hr hp h0 hK a
example (hL : L ≤ 2*r+1) : (1 - phi S K) * row K a ≤ (↑(2*r+1 : ℕ) : ℝ)^d :=
  row_small hL hK S a
example : chi d L J β = row (β*J) a := chi_row hl J β a
example : phi (cube d (r+1)) K = test d r K := phi_test d r K
example : (1 - test d r (β*J)) * chi d L J β ≤ (2*(r:ℝ)+3)^d :=
  shell_bound hl (mul_nonneg hb hJ.le) r
example (ht : test d r (β*J) < 1) :
    ∑ j, Susc.corr J β a j ≤ (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  row_limit hl (mul_nonneg hb hJ.le) ht a
example (hs : Summable (G (d := d) K)) : Tendsto (fun r => test d r K) atTop (𝓝 0) :=
  test_zero hK hs
example (hx : ∃ᶠ L in atTop, chi d L J β ≤ X) :
    ∑' z : PhaseSite d, G (β*J) z ≤ X := sum_sparse (mul_nonneg hb hJ.le) hx
example : ENNReal.ofReal β < criticalBeta d J ↔ Contracting d (β*J) := phase_shape hJ hb
example : ENNReal.ofReal β < criticalBeta d J ↔ Summable (G (d := d) (β*J)) := phase_sum hJ hb
example : ENNReal.ofReal β < criticalBeta d J ↔ ∃ r, test d r (β*J) < 1 := phase_test hJ hb
example : ENNReal.ofReal β < criticalBeta d J ↔ Tendsto (fun r => test d r (β*J)) atTop (𝓝 0) :=
  phase_vanishing hJ hb
example : ENNReal.ofReal β < criticalBeta d J ↔ ChiBound d J β := phase_chi hJ hb
example : ENNReal.ofReal β < criticalBeta d J ↔ SparseChi d J β := phase_sparse hJ hb
example (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    Tendsto (fun L => chi d L J β) atTop atTop := chi_diverges hJ hb he
example (he : criticalBeta d J ≤ ENNReal.ofReal β) : 1 ≤ phi S (β*J) := shell_fail hJ hb he h0
example : ∀ᶠ r : ℕ in atTop, test d r (β*J) < 1/2 ∧
      (∀ z : PhaseSite d, ∀ i : Fin d, ∀ n : ℕ, n*(d*(r+1)+1) ≤ (z i).natAbs → G (β*J) z ≤ (1/2)^n) ∧
      (∀ L : ℕ, 3 ≤ L → ∀ i j : TorusSite d L, ∀ n : ℕ,
        n*(d*(r+1)+1) ≤ torusDepth i j → Susc.corr J β i j ≤ (1/2)^n) :=
  geometric hJ hb hβ (by norm_num)
example (ht : test d r (β*J) < 1) (bd : BDInput) : AllRegionDecay d J h β κ :=
  decay_of_test hJ hb hk ht bd
example (bd : 0 < β → BDInput) : AllRegionDecay d J h β κ := corollary82 hJ hb hk hβ bd
example (bd : 0 < β → influenceRate d J h β ≤ 0 → BDInput) :
    AllRegionDecay d J h β κ := sharp82 hJ hb hk hβ bd
example : AllRegionDecay 1 J 0 β κ := chain82 hJ hb hk
example (bd : 0 < β → BDInput) :
    ENNReal.ofReal β < criticalBeta d J ↔ AllRegionDecay d J 0 β κ :=
  zero_phase_iff hd hJ hb hk bd
example (bd : 0 < β → BDInput) : StableForAllBudgets d J h β κ :=
  subcritical_stability hd hJ hb hk hβ bd
example (bd : 0 < β → BDInput) : GapRelaxation (uInfinity d J h β) :=
  subcritical_gap hd hJ hb hβ bd
example {p : ℝ} [Weighted.Bath p] (hα : 0 < Weighted.dephasingRate d J h β κ)
    (bd : 0 < β → BDInput) :
    Weighted.StableForAllBudgets d J h β κ := weighted_below hd hJ hb hk hα hβ bd
example (bd : 0 < β → ENNReal.ofReal β < criticalBeta d J → influenceRate d J h β ≤ 0 → BDInput)
    (hc : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → MOResetConditions d J h β →
      MOWeakMixing d J h β → MeanRelaxation (phaseMean d J h β)) :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) :=
  real_torus hd hJ hb hk bd hc hm
end


section
open IsingStability.Stopped
variable {d L : ℕ} {J h β κ X t : ℝ}
example (x : Spin ↥(bdAll d L)) : inducedZeroLaw J (bdAll d L) β x = gibbsProb J 0 β (bdForget x) :=
  bdUniv_zero J β x
example (i j : ↥(bdAll d L)) :
    ∑ x, inducedZeroLaw J (bdAll d L) β x * spinSign (x i) * spinSign (x j) =
      Susc.corr J β i.val j.val := bdUniv_pair J β i j
example (hJ : 0 ≤ J) (i : ↥(bdAll d L)) :
    bdRow (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) 0) i =
      ∑ j, Susc.corr J β i.val j := bdLaw_row J β hJ i
example (hJ : 0 ≤ J) :
    (∀ i : ↥(bdAll d L), bdRow (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) 0) i ≤ X) ↔
    ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X := bdLaw_row_iff J β hJ X
example (hJ : 0 ≤ J) (hb : 0 ≤ β) : 0 < rowGamma d J β X := rowGamma_pos d hJ hb X
example (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (n : ℕ) :
    LawLSI (bdPinLaw J h β I τ n) (rowGamma d J β X) := row_pin_LSI hl hJ hb hu bd I τ n
example (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (τ : Spin (TorusSite d L)) :
    FrozenLSI J h β ∅ τ (rowGamma d J β X) := row_frozen_LSI hl hJ hb hu bd ∅ τ
example (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (x : Spin ↥I) (ht : 0 ≤ t) :
    frozenEntropy J h β I τ x t ≤ (I.card : ℝ) * Real.log (1 / rateFloor d J h β) *
      Real.exp (-(2 * (rateFloor d J h β * rowGamma d J β X))*t) :=
  row_entropy hl hJ hb hu bd I τ x ht
example (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 < β) (hk : 0 ≤ κ)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (A : Finset (TorusSite d L)) (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (rowCost κ + 2 * Real.sqrt (Real.log (1 / rateFloor d J h β) / 2)) * A.card *
      Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * rowGamma d J β X)*t) :=
  row_region_linear hl hJ hb hk hu bd A ht
example (hk : 0 < κ) : rowCost κ = 1 := by simp [rowCost,hk.ne']
example : rowCost 0 = 3 := by simp [rowCost]
example (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hrow : ∀ L : ℕ, 3 ≤ L → ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X)
    (bd : BDInput) : AllRegionDecay d J h β κ := rows_decay hJ hb hk hrow bd
example (hJ : 0 < J) (hk : 0 ≤ κ) : AllRegionDecay d J h 0 κ :=
  rows_decay_or_zero hJ le_rfl hk (fun h => False.elim (lt_irrefl _ h))
end

section
open IsingStability.Stopped IsingStability.Stopped.Susc.Free IsingStability.Stopped.Susc.Free.SL
variable {d N : ℕ} {K : ℝ} {i j : ↥(cube d N)} {S : Finset (Vertex d N)}
example : ghostShape S ⊆ cube d N := ghostShape_sub S
example (hn : none ∉ S) (e : Label d N) :
    phaseMove e.1.val e.2 ∈ ghostShape S ↔ q0 e ∈ S := ghostShape_tip hn e
example (hn : none ∉ S) (hi : some i ∈ S) (hj : some j ∈ S) :
    SL.corr p0 q0 K (FK.inner p0 q0 (H d N) S) (some i) (some j) =
      finiteCorr K (ghostShape S) i.val j.val := ghost_inner_free S hn K hi hj
example (f : Vertex d N → Vertex d N → ℝ) (hf : ∀ v, f none v = 0) :
    ∑ e ∈ H d N, (f (p0 e) (q0 e) + f (q0 e) (p0 e)) =
      ∑ e : Label d N, f (p0 e) (q0 e) := ghost_orient f hf
example (hi : i.val = 0) (hs : some i ∈ S) (hn : none ∉ S) :
    phi (ghostShape S) K = Real.tanh K * FK.cost p0 q0 K (H d N) (some i) S :=
  ghost_phi_eq hi hs hn
example (hK : 0 ≤ K) (hi : i.val = 0) (hs : some i ∈ S) (hn : none ∉ S)
    (hc : FK.cost p0 q0 K (H d N) (some i) S < 1) :
    ∃ A : Finset (PhaseSite d), 0 ∈ A ∧ phi A K < 1 := ghost_to_phi hK hi hs hn hc
example (hK : 0 ≤ K) (hi : i.val = 0)
    (h : ¬FK.sep p0 q0 K (H d N) (some i) none) :
    ∃ A : Finset (PhaseSite d), 0 ∈ A ∧ phi A K < 1 := ghost_low_phi hK hi h
variable {J β β' : ℝ}
example (hK : 0 ≤ K) (hj : K ≤ β) :
    FK.cost p0 q0 K (H d N) (some i) S ≤ FK.cost p0 q0 β (H d N) (some i) S :=
  FK.cost_coupling p0 q0 hK hj (H d N) (some i) S
example (hJ : 0 < J) (hb : 0 ≤ β) (hb' : β ≤ β')
    (hs : ∀ (n : ℕ) (v : ↥(cube d n)), v.val = 0 → FK.sep p0 q0 (β*J) (H d n) (some v) none)
    (hder : ∀ (n : ℕ) (v : ↥(cube d n)) (k : ℝ), 0 ≤ k → FK.sep p0 q0 k (H d n) (some v) none →
      ∃ r, HasDerivAt (fun t => SL.corr p0 q0 t (H d n) (some v) none) r k ∧
        1 - SL.corr p0 q0 k (H d n) (some v) none ≤ r) :
    1 - Real.exp (β*J-β'*J) ≤ slabMStar d J β' :=
  FK.ordered_lower hJ hb hb' hs hder
example (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J)
    (hder : ∀ (n : ℕ) (v : ↥(cube d n)) (k : ℝ), 0 ≤ k → FK.sep p0 q0 k (H d n) (some v) none →
      ∃ r, HasDerivAt (fun t => SL.corr p0 q0 t (H d n) (some v) none) r k ∧
        1 - SL.corr p0 q0 k (H d n) (some v) none ≤ r) :
    ∃ A : Finset (PhaseSite d), 0 ∈ A ∧ phi A (β*J) < 1 := by
  obtain ⟨_,_,_,hi,hs,hn,hc⟩ := FK.from_derivative hJ hb he hder
  exact ghost_to_phi (mul_nonneg hb hJ.le) hi hs hn hc
end


section
open IsingStability.Stopped IsingStability.Stopped.Susc.Free
open IsingStability.Stopped.Susc.Free.SL IsingStability.Stopped.Susc.Free.SL.FK
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
  (p q : L → V) (G A B : Finset L) (a b i j : V) (S : Finset V) {K K' t c : ℝ}

example : 0 < cnt p q G := cnt_pos p q G
example (e : L) : cnt p q (insert e A) =
    (1 + link p q (p e) (q e) A) / 2 * cnt p q A :=
  cnt_insert p q A _
example (ht : 0 ≤ t) :
    wt p q t A * wt p q t B ≤ wt p q t (A ∩ B) * wt p q t (A ∪ B) :=
  wt_super p q ht A B
example : (∑ x, Real.exp (logWt p q K G x)) =
    Real.exp (-K)^G.card * mass p q (act K) G := norm_eq p q G K
example : (∑ A ∈ G.powerset, link p q a b A * wt p q (act K) A) =
    corr p q K G a b * mass p q (act K) G := link_eq p q G K a b
example (hb : b ∉ S) (hi : ∀ e ∈ B, p e ∈ S ∧ q e ∈ S) :
    zone p q b (A ∪ B) = S ↔ zone p q b A = S := zone_union hb hi
example (ha : a ∈ S) (hb : b ∉ S) (hi : i ∈ S) :
    ∑ A ∈ fiber p q G b S, link p q a i A * wt p q (act K) A =
      corr p q K (FK.inner p q G S) a i * ∑ A ∈ fiber p q G b S, wt p q (act K) A :=
  FK.conditional p q G K a b i ha hb hi
example : (link p q a b A * link p q i j A + bonus p q a b i j A) * cnt p q A ≤
      spinSum p q A (fun x => sgn a b x * sgn i j x) := FK.quad p q a b i j A
example (hk : 0 ≤ K) :
    ∑ A ∈ G.powerset, bonus p q a b i j A * wt p q (act K) A ≤
      (FK.obs p q K G (fun x => sgn a b x * sgn i j x) / (∑ x, Real.exp (logWt p q K G x)) -
        corr p q K G a b * corr p q K G i j) * mass p q (act K) G :=
  FK.covariance p q G a b i j hk
example (hk : 0 ≤ K)
    (hs : ∀ S : Finset V, a ∈ S → b ∉ S → c ≤ cost p q K G a S) :
    ∃ r, HasDerivAt (fun t => corr p q t G a b) r K ∧ c * (1 - corr p q K G a b) ≤ r :=
  FK.derivative p q G a b hk hs
example (hk : 0 ≤ K) (h : K ≤ K')
    (hs : ∀ S : Finset V, a ∈ S → b ∉ S → c ≤ cost p q K G a S) :
    1 - corr p q K' G a b ≤ (1 - corr p q K G a b) * Real.exp (c*(K-K')) :=
  FK.scaled p q hk h hs
variable {d : ℕ} {J β : ℝ}

example (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J) :
    ∃ (N : ℕ) (i : ↥(cube d N)) (S : Finset (Vertex d N)), i.val = 0 ∧ some i ∈ S ∧
      none ∉ S ∧ cost p0 q0 (β*J) (H d N) (some i) S < 1 := FK.sharp hJ hb he
example (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J) (hc : 0 < c) :
    ∃ (N : ℕ) (i : ↥(cube d N)) (S : Finset (Vertex d N)), i.val = 0 ∧ some i ∈ S ∧
      none ∉ S ∧ cost p0 q0 (β*J) (H d N) (some i) S < c := FK.cheap hJ hb he hc
example (hJ : 0 < J) (hb : 0 ≤ β) (hc : 0 < c) (hu : c ≤ 1) :
    AllCuts d (β*J) c ↔ criticalBeta d J ≤ ENNReal.ofReal β := FK.cut_threshold hJ hb hc hu
example (hJ : 0 < J) (hf : criticalBeta d J ≠ ⊤) :
    AllCuts d ((criticalBeta d J).toReal*J)
      (Real.tanh ((criticalBeta d J).toReal*J))⁻¹ := FK.critical_cuts hJ hf
example (hJ : 0 < J) (hb : 0 ≤ β) (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    1 - Real.exp (((criticalBeta d J).toReal*J - β*J) /
      Real.tanh ((criticalBeta d J).toReal*J)) ≤ slabMStar d J β :=
  FK.critical_exponential hJ hb he
end


section
open IsingStability.Stopped IsingStability.Stopped.Susc.Free.SL IsingStability.Stopped.Susc.Free.SL.FK
example {L : Type} [DecidableEq L] (H : Finset L) (f g u v : Finset L → ℝ)
    (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A) (hu : ∀ A, 0 ≤ u A) (hv : ∀ A, 0 ≤ v A)
    (h : ∀ A ⊆ H, ∀ B ⊆ H, f A * g B ≤ u (A ∩ B) * v (A ∪ B)) :
    (∑ A ∈ H.powerset, f A) * (∑ B ∈ H.powerset, g B) ≤
      (∑ A ∈ H.powerset, u A) * (∑ B ∈ H.powerset, v B) :=
  FK.four H f g u v hf hg hu hv h
example {L : Type} [DecidableEq L] (H : Finset L) (w f g : Finset L → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A)
    (mf : Monotone f) (mg : Monotone g)
    (h : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B)) :
    (∑ A ∈ H.powerset, f A * w A) * (∑ B ∈ H.powerset, g B * w B) ≤
      (∑ A ∈ H.powerset, w A) * (∑ B ∈ H.powerset, f B * g B * w B) :=
  FK.assoc H w f g hw hf hg mf mg h
example {V L : Type} [Fintype V] [DecidableEq V] (p q : L → V) (H : Finset L) (f : Spin V → ℝ) (K : ℝ) :
    HasDerivAt (fun t => obs p q t H f)
      (∑ e ∈ H, obs p q K H (fun x => f x * sgn (p e) (q e) x)) K :=
  FK.obs_deriv p q H f K
example {f g : ℝ → ℝ} {u v K : ℝ}
    (hf : HasDerivAt f u K) (hg : HasDerivAt g v K) (hp : ∀ t, 0 < g t) :
    HasDerivAt (fun t => f t/g t) (u/g K - f K/g K*(v/g K)) K :=
  FK.ratio_deriv hf hg hp
example {V L : Type} [Fintype V] [DecidableEq V] (p q : L → V) (H : Finset L) (a b : V) (K : ℝ) :
    HasDerivAt (fun t => corr p q t H a b)
      (∑ e ∈ H, (obs p q K H (fun x => sgn a b x * sgn (p e) (q e) x) /
        (∑ x, Real.exp (logWt p q K H x)) - corr p q K H a b * corr p q K H (p e) (q e))) K :=
  FK.corr_deriv p q H a b K
end
section
open IsingStability.Stopped IsingStability.Stopped.Susc IsingStability.Stopped.Susc.Rate
variable {d L m : ℕ} {J β K W κ t δ x : ℝ}
example (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    20/21*x ≤ Real.log (1+x+x^2/2) :=
  log_extra29 hx hu
example (hd : 2 ≤ d) (hl : 256 ≤ L) (hm : 21*L ≤ 266*m)
    (hx : 0 ≤ x) (hu : x ≤ 1/2) (h : (1+x+x^2/2)^m ≤ 2*d*(L:ℝ)^d) :
    x * L ≤ 15*d*Real.log L :=
  sharp_log29 hd hl hm hx hu h
example (hd : 2 ≤ d) (hl : 3 ≤ L) (hs : L ≤ 255) :
    (L:ℝ) ≤ 15*(d:ℝ)^2 * Real.log L :=
  small_scale29 hd hl hs
example (hd : 2 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Free.SL.Charged d K W) (hw : W ≤ d) :
    mswSpectralGap d L (β*J) ≤ 225*(d:ℝ)^4*(Real.log L / L)^2 :=
  all_sides29 hd hl hJ hb hK hk h hw
example (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : Free.SL.criticalBeta d J ≤ ENNReal.ofReal β) :
    mswSpectralGap d L (β*J) ≤ 225*(d:ℝ)^4*(Real.log L / L)^2 :=
  full_gap29 hd hl hJ hb he
example (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Free.SL.criticalBeta d J ≤ ENNReal.ofReal β) :
    slowScale (Real.log 2 / (225*(d:ℝ)^4)) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  full_time29 hd hl hJ hb hk he
example (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Free.SL.criticalBeta d J ≤ ENNReal.ofReal β) (ht : 0 ≤ t) :
    Real.exp (-(225*(d:ℝ)^4*(Real.log L / L)^2)*t) ≤ gibbsDistance d L J 0 β κ t :=
  full_distance29 hd hl hJ hb hk he ht
example (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Free.SL.criticalBeta d J ≤ ENNReal.ofReal β) (hδ : 0 < δ) :
    slowScale (Real.log (1/δ) / (225*(d:ℝ)^4)) L ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ :=
  full_error29 hd hl hJ hb hk he hδ
end

