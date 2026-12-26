import Cov30Odds
import Cov30Mix
import Cov30Weights
import Ent30Defs
import Geo30Defs
import Geo30Arc
import Geo30Plan
import Wing30Mixed
import Wing30Pin
import Cov30Erase
import Cov30Split
import Cov30Field
import Ent30Means
import Ent30Scale
import Geo30Charge
import Geo30Cycle
import Geo30Linear
import Wing30Atoms
import Wing30Condition
import Cov30Core
import Cov30Adjust
import Cov30Pin
import Ent30Center
import Ent30Gibbs
import Ent30Quasi
import Geo30Mean
import Geo30Scale
import Geo30Weight
import Wing30Cov
import Wing30Criterion
import Wing30Floor
import Wing30Log
import Cov30DSS
import Cov30Identity
import Cov30Compare
import Cov30Physical
import Ent30Diameter
import Ent30Path
import Ent30Flip
import Geo30Product
import Geo30Split
import Geo30
import Wing30Second
import Cov30Periodic
import Cov30Frozen
import Ent30Terminal
import Wing30Ratio
import Wing30Test
import Cov30Swing
import Cov30Tilt
import Ent30HS
import Ent30Swap
import Geo30Direct
import Wing30Step
import Wing30Base
import Wing30Transfer
import Cov30Optimize
import Cov30Reweight
import Cov30Limit
import Ent30Bernoulli
import Ent30Independent
import Ent30Product
import Wing30LSI
import Wing30Decay
import Cov30Uniform
import Cov30Rows
import Geo30Explicit
import Wing30Osc
import Wing30Torus
import Wing30Direct
import Wing30Relative
import Wing30Field
import Wing30Phase

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Wing.Compare
#print IsingStability.Stopped.Wing.Test
#print IsingStability.Stopped.Wing.pin
#print IsingStability.Stopped.Wing.gamma
#print IsingStability.Stopped.Wing.cost
#print IsingStability.Stopped.Geo.P
#print IsingStability.Stopped.Geo.Step
#print IsingStability.Stopped.Geo.Direct
#print IsingStability.Stopped.Geo.explicit
#print IsingStability.Stopped.Ent.H
#print IsingStability.Stopped.DSS.Compare
#print IsingStability.Stopped.FrozenLSI
#check IsingStability.Stopped.DSS.val_order
#check IsingStability.Stopped.DSS.mix_mono
#check IsingStability.Stopped.DSS.exists_shift
#check IsingStability.Stopped.DSS.odds_shift
#check IsingStability.Stopped.DSS.alpha_bounds
#check IsingStability.Stopped.DSS.mix_upper
#check IsingStability.Stopped.DSS.mix_ref
#check IsingStability.Stopped.DSS.Z_pos
#check IsingStability.Stopped.DSS.law_E
#check IsingStability.Stopped.DSS.energy_neg
#check IsingStability.Stopped.DSS.mag_neg
#check IsingStability.Stopped.Ent.mass_nn
#check IsingStability.Stopped.Ent.atom_le
#check IsingStability.Stopped.Ent.cond_nn
#check IsingStability.Stopped.Ent.mul_cond
#check IsingStability.Stopped.Ent.mass_sum
#check IsingStability.Stopped.Ent.mass_one
#check IsingStability.Stopped.Ent.cond_sum
#check IsingStability.Stopped.Geo.mono
#check IsingStability.Stopped.Geo.roll_lt
#check IsingStability.Stopped.Geo.roll_inj
#check IsingStability.Stopped.Geo.roll_dist
#check IsingStability.Stopped.Geo.full
#check IsingStability.Stopped.Geo.arc_sub
#check IsingStability.Stopped.Geo.shifted
#check IsingStability.Stopped.Geo.depth
#check IsingStability.Stopped.Geo.card_box
#check IsingStability.Stopped.Geo.width_pos
#check IsingStability.Stopped.Geo.budget
#check IsingStability.Stopped.Geo.successive
#check IsingStability.Stopped.Wing.telescope
#check IsingStability.Stopped.Wing.mixed
#check IsingStability.Stopped.Wing.view_fill
#check IsingStability.Stopped.Wing.fill_out
#check IsingStability.Stopped.Wing.fill_view
#check IsingStability.Stopped.Wing.view_iff
#check IsingStability.Stopped.Wing.pin_fill
#check IsingStability.Stopped.Wing.pin_eval
#check IsingStability.Stopped.Wing.pin_nn
#check IsingStability.Stopped.Wing.pin_one
#check IsingStability.Stopped.DSS.energy_pin
#check IsingStability.Stopped.DSS.energy_congr
#check IsingStability.Stopped.DSS.mass_pos
#check IsingStability.Stopped.DSS.odds_pos
#check IsingStability.Stopped.DSS.E_const
#check IsingStability.Stopped.DSS.sum_update
#check IsingStability.Stopped.DSS.total_pinned
#check IsingStability.Stopped.DSS.E_split
#check IsingStability.Stopped.DSS.pin_single
#check IsingStability.Stopped.DSS.coord_self
#check IsingStability.Stopped.DSS.mag_congr
#check IsingStability.Stopped.DSS.odds_congr
#check IsingStability.Stopped.DSS.cond_congr
#check IsingStability.Stopped.DSS.mag_coord
#check IsingStability.Stopped.DSS.mag_one
#check IsingStability.Stopped.Ent.avg_nn
#check IsingStability.Stopped.Ent.avg_pos
#check IsingStability.Stopped.Ent.disintegrate
#check IsingStability.Stopped.Ent.avg_sum
#check IsingStability.Stopped.Ent.center_sum
#check IsingStability.Stopped.Ent.chain
#check IsingStability.Stopped.Ent.push_log
#check IsingStability.Stopped.Ent.push_sq
#check IsingStability.Stopped.Ent.xlog_mul
#check IsingStability.Stopped.Ent.H_mul
#check IsingStability.Stopped.Ent.zero_ent
#check IsingStability.Stopped.Ent.H_nn
#check IsingStability.Stopped.Geo.sdiff_formula
#check IsingStability.Stopped.Geo.duplicate
#check IsingStability.Stopped.Geo.load
#check IsingStability.Stopped.Geo.cycle
#check IsingStability.Stopped.Geo.interval
#check IsingStability.Stopped.Wing.prob_empty
#check IsingStability.Stopped.Wing.prob_insert
#check IsingStability.Stopped.Wing.prob_double
#check IsingStability.Stopped.Wing.mass_union
#check IsingStability.Stopped.Wing.event_iff
#check IsingStability.Stopped.Wing.pin_factor
#check IsingStability.Stopped.Wing.mass_ratio
#check IsingStability.Stopped.Wing.mass_positive
#check IsingStability.Stopped.Wing.pin_cond
#check IsingStability.Stopped.DSS.compare_lower
#check IsingStability.Stopped.DSS.odds_le
#check IsingStability.Stopped.DSS.coord_monotone
#check IsingStability.Stopped.DSS.pair_step
#check IsingStability.Stopped.DSS.mag_add
#check IsingStability.Stopped.DSS.mag_remove
#check IsingStability.Stopped.DSS.shift_compare
#check IsingStability.Stopped.DSS.addSpin_true
#check IsingStability.Stopped.DSS.addSpin_false
#check IsingStability.Stopped.DSS.cond_inc
#check IsingStability.Stopped.DSS.cond_compare
#check IsingStability.Stopped.DSS.mag_zero
#check IsingStability.Stopped.DSS.compare_empty
#check IsingStability.Stopped.Ent.error_bound
#check IsingStability.Stopped.Ent.product_bound
#check IsingStability.Stopped.Ent.center_bound
#check IsingStability.Stopped.Ent.scalar_kl
#check IsingStability.Stopped.Ent.gibbs_point
#check IsingStability.Stopped.Ent.gibbs_bound
#check IsingStability.Stopped.Ent.center_eq
#check IsingStability.Stopped.Ent.quasi_normalized
#check IsingStability.Stopped.Ent.quasi
#check IsingStability.Stopped.Geo.one_rate
#check IsingStability.Stopped.Geo.mean
#check IsingStability.Stopped.Geo.nscale
#check IsingStability.Stopped.Geo.scale_lt
#check IsingStability.Stopped.Geo.polynomial
#check IsingStability.Stopped.Geo.tiny
#check IsingStability.Stopped.Geo.cutoff
#check IsingStability.Stopped.Geo.pos_size
#check IsingStability.Stopped.Geo.weight_low
#check IsingStability.Stopped.Geo.weight_hi
#check IsingStability.Stopped.Geo.major
#check IsingStability.Stopped.Geo.size_drop
#check IsingStability.Stopped.Geo.weight_drop
#check IsingStability.Stopped.Wing.hit_one
#check IsingStability.Stopped.Wing.hit_two
#check IsingStability.Stopped.Wing.hit_cov
#check IsingStability.Stopped.Wing.pin_cov
#check IsingStability.Stopped.Wing.pair_cost
#check IsingStability.Stopped.Wing.one_floor
#check IsingStability.Stopped.Wing.terminal_atom
#check IsingStability.Stopped.Wing.two_floor
#check IsingStability.Stopped.Wing.log_comparison
#check IsingStability.Stopped.Wing.density
#check IsingStability.Stopped.DSS.step
#check IsingStability.Stopped.DSS.compare_on
#check IsingStability.Stopped.DSS.dss
#check IsingStability.Stopped.DSS.pin_pair
#check IsingStability.Stopped.DSS.cov_mix
#check IsingStability.Stopped.DSS.val_sq
#check IsingStability.Stopped.DSS.cov_split
#check IsingStability.Stopped.DSS.mag_sq
#check IsingStability.Stopped.DSS.cond_zero
#check IsingStability.Stopped.DSS.pair_zero
#check IsingStability.Stopped.DSS.influence
#check IsingStability.Stopped.DSS.scaled_cov
#check IsingStability.Stopped.DSS.abs_cov
#check IsingStability.Stopped.DSS.scaled_bond
#check IsingStability.Stopped.DSS.bdLaw_energy
#check IsingStability.Stopped.DSS.bdLaw_E
#check IsingStability.Stopped.DSS.energy_zero
#check IsingStability.Stopped.DSS.torus_pair
#check IsingStability.Stopped.Ent.tangent
#check IsingStability.Stopped.Ent.ent_variance
#check IsingStability.Stopped.Ent.diameter_pair
#check IsingStability.Stopped.Ent.diameter_var
#check IsingStability.Stopped.Ent.diameter
#check IsingStability.Stopped.Ent.path_scalar
#check IsingStability.Stopped.Ent.path
#check IsingStability.Stopped.Ent.turn_nn
#check IsingStability.Stopped.Ent.turn_pair
#check IsingStability.Stopped.Ent.turn_bound
#check IsingStability.Stopped.Geo.lengths
#check IsingStability.Stopped.Geo.shorter
#check IsingStability.Stopped.Geo.cost_low
#check IsingStability.Stopped.Geo.cost_high
#check IsingStability.Stopped.Geo.cost_step
#check IsingStability.Stopped.Geo.split_plan
#check IsingStability.Stopped.Geo.merge
#check IsingStability.Stopped.Geo.boxes
#check IsingStability.Stopped.Geo.uniform
#check IsingStability.Stopped.Wing.conditional_log
#check IsingStability.Stopped.Wing.second_log
#check IsingStability.Stopped.DSS.spinCov_eq
#check IsingStability.Stopped.DSS.coupling_properties
#check IsingStability.Stopped.DSS.periodic_scaled
#check IsingStability.Stopped.DSS.periodic_abs
#check IsingStability.Stopped.DSS.cov_limit
#check IsingStability.Stopped.DSS.frozen_scaled
#check IsingStability.Stopped.DSS.frozen_abs
#check IsingStability.Stopped.DSS.frozen_bound
#check IsingStability.Stopped.Ent.terminal_card
#check IsingStability.Stopped.Ent.terminal_strong
#check IsingStability.Stopped.Ent.terminal
#check IsingStability.Stopped.Wing.log_ratio
#check IsingStability.Stopped.Wing.ratio
#check IsingStability.Stopped.Wing.avg_grad
#check IsingStability.Stopped.Wing.test_nn
#check IsingStability.Stopped.Wing.child
#check IsingStability.Stopped.DSS.one_interior
#check IsingStability.Stopped.DSS.hit_var
#check IsingStability.Stopped.DSS.hit_bound
#check IsingStability.Stopped.DSS.swing_bound
#check IsingStability.Stopped.DSS.hit_lower
#check IsingStability.Stopped.DSS.hit_law
#check IsingStability.Stopped.DSS.tilted
#check IsingStability.Stopped.DSS.tilt_estimate
#check IsingStability.Stopped.Ent.cost_nn
#check IsingStability.Stopped.Ent.cost_eq
#check IsingStability.Stopped.Ent.compare
#check IsingStability.Stopped.Ent.perturb
#check IsingStability.Stopped.Ent.cross_in
#check IsingStability.Stopped.Ent.cross_out
#check IsingStability.Stopped.Ent.cross_pin
#check IsingStability.Stopped.Ent.cross_field
#check IsingStability.Stopped.Ent.cross_symm
#check IsingStability.Stopped.Geo.positive_n
#check IsingStability.Stopped.Geo.direct_step
#check IsingStability.Stopped.Geo.direct
#check IsingStability.Stopped.Wing.compare
#check IsingStability.Stopped.Wing.exponential
#check IsingStability.Stopped.Wing.step
#check IsingStability.Stopped.Wing.terminal
#check IsingStability.Stopped.Wing.base_pos
#check IsingStability.Stopped.Wing.scale
#check IsingStability.Stopped.Wing.pin_H
#check IsingStability.Stopped.Wing.pin_grad
#check IsingStability.Stopped.Wing.transfer
#check IsingStability.Stopped.DSS.optimize
#check IsingStability.Stopped.DSS.log_control
#check IsingStability.Stopped.DSS.optimize_log
#check IsingStability.Stopped.DSS.law_pos
#check IsingStability.Stopped.DSS.law_sum
#check IsingStability.Stopped.DSS.bump_exp
#check IsingStability.Stopped.DSS.reweight
#check IsingStability.Stopped.DSS.tilt_full
#check IsingStability.Stopped.DSS.tilt_frozen
#check IsingStability.Stopped.Ent.two_spins
#check IsingStability.Stopped.Ent.bernoulli
#check IsingStability.Stopped.Ent.pin_support
#check IsingStability.Stopped.Ent.singleton_product
#check IsingStability.Stopped.Ent.empty_product
#check IsingStability.Stopped.Ent.prod_sum
#check IsingStability.Stopped.Ent.independent
#check IsingStability.Stopped.Ent.product_tensor
#check IsingStability.Stopped.Ent.product
#check IsingStability.Stopped.Wing.uniform_from_scale
#check IsingStability.Stopped.Wing.frozen_LSI
#check IsingStability.Stopped.Wing.worst
#check IsingStability.Stopped.Wing.regional
#check IsingStability.Stopped.Wing.linear
#check IsingStability.Stopped.Wing.of_LSI
#check IsingStability.Stopped.Wing.corollary82
#check IsingStability.Stopped.Wing.subcritical
#check IsingStability.Stopped.Wing.zero_iff
#check IsingStability.Stopped.Wing.sub_gap
#check IsingStability.Stopped.DSS.uniform_log
#check IsingStability.Stopped.DSS.periodic_swing
#check IsingStability.Stopped.DSS.frozen_swing
#check IsingStability.Stopped.DSS.shell_row
#check IsingStability.Stopped.DSS.periodic_row
#check IsingStability.Stopped.DSS.frozen_row
#check IsingStability.Stopped.DSS.periodic_cov_row
#check IsingStability.Stopped.DSS.frozen_cov_row
#check IsingStability.Stopped.Geo.log_lower
#check IsingStability.Stopped.Geo.log_smaller
#check IsingStability.Stopped.Geo.start
#check IsingStability.Stopped.Geo.later
#check IsingStability.Stopped.Geo.tail
#check IsingStability.Stopped.Geo.explicit_small
#check IsingStability.Stopped.Geo.direct_explicit
#check IsingStability.Stopped.Geo.direct_bound
#check IsingStability.Stopped.Wing.relative_flip
#check IsingStability.Stopped.Wing.oscillation
#check IsingStability.Stopped.Wing.zero_poly
#check IsingStability.Stopped.Wing.weighted_below
#check IsingStability.Stopped.Wing.split_torus
#check IsingStability.Stopped.Wing.real_torus
#check IsingStability.Stopped.Wing.weighted_full
#check IsingStability.Stopped.Wing.strong_second
#check IsingStability.Stopped.Wing.strong_log_ratio
#check IsingStability.Stopped.Wing.strong_ratio
#check IsingStability.Stopped.Wing.direct_exp
#check IsingStability.Stopped.Wing.field_step
#check IsingStability.Stopped.Wing.relative_identity
#check IsingStability.Stopped.Wing.field_terminal
#check IsingStability.Stopped.Wing.gamma_pos
#check IsingStability.Stopped.Wing.field_scale
#check IsingStability.Stopped.Wing.shell_geometric
#check IsingStability.Stopped.Wing.shell_uniform
#check IsingStability.Stopped.Wing.field_uniform
#check IsingStability.Stopped.Wing.field_iff
#check IsingStability.Stopped.Wing.shell_decay
#check IsingStability.Stopped.Wing.sub_chain
#check IsingStability.Stopped.Wing.zero_relax
#check IsingStability.Stopped.Wing.relaxation
#check IsingStability.Stopped.Wing.weights

section
open IsingStability.Stopped.Wing IsingStability.Stopped.Susc.Free.SL
variable {d L a r : ℕ} {J h β κ : ℝ} (I X Y : Finset (TorusSite d L))
  (τ z : Spin (TorusSite d L)) (hx : X ⊆ I) (hy : Y ⊆ I) (hdj : Disjoint X Y)
  (hl : 3 ≤ L) (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
  (he : ENNReal.ofReal β < criticalBeta d J) (hr : test d r (β*J) ≤ 1/2)
example (u : Spin ↥I) : view I (fill I τ u) = u := view_fill I τ u
example : ∑ x, pin J h β I τ x = 1 := pin_one _ _ _ _ _
example (u : Spin ↥X) : Ent.cond (pin J h β I τ) (view X) u = pin J h β (I \ X) (fill X τ u) :=
  pin_cond _ _ _ _ _ _ hx u
example (u : Spin ↥X) : 0 < Ent.mass (pin J h β I τ) (view X) u :=
  mass_positive _ _ _ _ _ _ hx u
example : Wing.Compare d L J h β := Wing.compare h hl hJ.le hb
example {t : ℝ} (ht : ∀ i ∈ X, ∀ j ∈ Y, Susc.corr J β i j ≤ t) :
    |Real.log (prob (pin J h β I τ) z (X ∪ Y)) -
    Real.log (prob (pin J h β I τ) z X * prob (pin J h β I τ) z Y)| ≤
      X.card * (Y.card * (t / (4 * rateFloor d J h β ^ 2))) :=
  log_ratio hl hJ.le hb (Wing.compare h hl hJ.le hb) τ hx hy hdj ht z
example {t : ℝ} (ht0 : t ≤ 1/2) (ht : ∀ i ∈ X, ∀ j ∈ Y, Susc.corr J β i j ≤ t) :
    |Real.log (prob (pin J h β I τ) z (X ∪ Y)) -
    Real.log (prob (pin J h β I τ) z X * prob (pin J h β I τ) z Y)| ≤
      X.card * (Y.card * (8*t)) :=
  strong_log_ratio hl hJ.le hb τ hx hy hdj ht0 ht z
example {n : ℕ} (hn : I.card ≤ n) : Geo.P (Test J h β) I (Wing.base (rateFloor d J h β) n) :=
  terminal hl hJ.le hb I n hn
example {n : ℕ} (hn : I.card ≤ n) : Geo.P (Test J h β) I (2*Real.exp ((n:ℝ)*(4*d*J)*β)) :=
  field_terminal J h β I hl hJ.le hb n hn
example (F : Spin ↥I → ℝ) : ∑ i ∈ I, grad (pin J h β I τ) (fun x => F (view I x)) i =
    2 * flatFlipForm J h β I τ F := pin_grad _ _ _ _ _ F
example {C : ℝ} (hC : 0 < C) (hs : Geo.P (Test J h β) I C) : FrozenLSI J h β I τ C⁻¹ :=
  transfer J h β I τ hC hs
example (i j : TorusSite d L) (n : ℕ) (hn : n*(d*(r+1)+1) ≤ torusDepth i j) :
    Susc.corr J β i j ≤ (1/2)^n := shell_geometric hJ.le hb hr hl i j n hn
example : FrozenLSI J h β I τ (Wing.gamma d (d*(r+1)+1) J β) :=
  shell_uniform hd hJ.le hb hr hl h I τ
example : 0 < Wing.gamma d a J β := gamma_pos _ _ _ _
example : ∃ g : ℝ, 0 < g ∧ ∀ h : ℝ, ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L),
    ∀ τ, FrozenLSI J h β I τ g := field_uniform hd hJ hb he
example : ENNReal.ofReal β < criticalBeta d J ↔
    ∃ g : ℝ, 0 < g ∧ ∀ h : ℝ, ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L),
    ∀ τ, FrozenLSI J h β I τ g := field_iff hd hJ hb
example : AllRegionDecay d J h β κ := Wing.corollary82 hd hJ hb hk he
example : StableForAllBudgets d J h β κ := Wing.subcritical hd hJ hb hk he
example : ENNReal.ofReal β < criticalBeta d J ↔ AllRegionDecay d J 0 β κ := zero_iff hd hJ hb hk
example : ENNReal.ofReal β < criticalBeta d J ↔ HasPolyTime d (gibbsHalfTime d J 0 β κ) :=
  zero_poly hd hJ hb hk
example : ENNReal.ofReal β < criticalBeta d J ↔ GapRelaxation (uInfinity d J 0 β) :=
  zero_relax hd hJ hb
example : GapRelaxation (uInfinity 1 J h β) := sub_chain J h β hJ hb
example : GapRelaxation (uInfinity d J h β) := sub_gap hd hJ hb he
example {p : ℝ} [Weighted.Bath p] (ha : 0 < Weighted.dephasingRate d J h β κ) :
    Weighted.StableForAllBudgets d J h β κ := Wing.weighted_below hd hJ hb hk ha he
variable (hc : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → criticalBeta d J ≤ ENNReal.ofReal β → h ≠ 0 → MOResetConditions d J h β →
      MOWeakMixing d J h β → MeanRelaxation (phaseMean d J h β))
example : FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) :=
  Wing.real_torus hd hJ hb hk hc hm
example (hi : IsingRegion d h β (criticalBeta d J).toReal) : GapRelaxation (uInfinity d J h β) :=
  Wing.relaxation hd hJ hb hc hm hi
end


section
open IsingStability.Stopped IsingStability.Stopped.Ent
variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (f : Ω → ℝ)
  (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i) (hm : ∑ i, p i*f i = 1)
  {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1/2)
  (hr : ∀ a b, |Ent.mass p (fun i => (x i,y i)) (a,b) - Ent.mass p x a * Ent.mass p y b| ≤
    ε * (Ent.mass p x a * Ent.mass p y b))
example (a : X) : 0 ≤ Ent.mass p x a := mass_nn p x hp a
example (i : Ω) : p i ≤ Ent.mass p x (x i) := atom_le p x hp i
example (a : X) (i : Ω) : Ent.mass p x a * Ent.cond p x a i =
    if x i = a then p i else 0 := mul_cond p x hp a i
example : ∑ a, Ent.mass p x a = 1 := mass_one p x hn
example : ∑ a, Ent.mass p x a * Ent.avg p x f a = ∑ i, p i * f i := avg_sum p x f hp
example : ∑ a, Ent.mass p x a * Ent.H (Ent.cond p x a) f =
    Ent.H p f - Ent.H (Ent.mass p x) (Ent.avg p x f) := chain p x f hp
example (a : ℝ) : Ent.H p (fun i => a * f i) = a * Ent.H p f := H_mul p f a
example (hz : (∑ i, p i*f i) = 0) : Ent.H p f = 0 := zero_ent p f hf hp hz
example : 0 ≤ Ent.H p f := H_nn p f hp hn hf
example : (∑ a, Ent.mass p x a * |Ent.avg p x f a - 1|)^2 / 2 ≤
    Ent.H (Ent.mass p x) (Ent.avg p x f) := push_sq p x f hp hn hf hm
example : Ent.H (Ent.mass p x) (Ent.avg p x f) + Ent.H (Ent.mass p y) (Ent.avg p y f) ≤
    Ent.H p f + (∑ i, p i * (Ent.avg p x f (x i) * Ent.avg p y f (y i))) - 1 :=
  gibbs_bound p x y f hp hf hm
example : ∑ i, p i * ((Ent.avg p x f (x i) - 1) * (Ent.avg p y f (y i) - 1)) ≤
    ε * (Ent.H (Ent.mass p x) (Ent.avg p x f) + Ent.H (Ent.mass p y) (Ent.avg p y f)) :=
  center_bound p x y f hp hn hf hm he hr
example : Ent.H p f ≤ (1-ε)/(1-2*ε) *
    ((∑ a, Ent.mass p x a * Ent.H (Ent.cond p x a) f) +
     (∑ b, Ent.mass p y b * Ent.H (Ent.cond p y b) f)) := quasi p x y f hp hn hf he he' hr
example (hu : ∀ a b, Ent.mass p (fun i => (x i,y i)) (a,b) = Ent.mass p x a * Ent.mass p y b) :
    Ent.H p f ≤ (∑ a, Ent.mass p x a * Ent.H (Ent.cond p x a) f) +
      (∑ b, Ent.mass p y b * Ent.H (Ent.cond p y b) f) := by
  simpa using quasi p x y f hp hn hf (le_refl (0:ℝ)) (by norm_num) (by simp [hu])
example (F : Ω → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hh : ∀ i j, 0 < p i → 0 < p j → (F i - F j)^2 ≤ D) :
    Ent.H p (fun i => F i^2) ≤ 2*D := diameter p F hp hn hd hh
end
section
open IsingStability.Stopped IsingStability.Stopped.Ent
variable {V : Type} [Fintype V] [DecidableEq V] (p : Spin V → ℝ) (I : Finset V)
    (τ : Spin V) (F : Spin V → ℝ) {p₀ : ℝ} {n : ℕ}
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (h₀ : 0 < p₀) (hN : I.card ≤ n)
    (hs : ∀ x, if (∀ i, i ∉ I → x i = τ i) then p₀ ≤ p x else p x = 0)
example (x : Spin V) (i : V) :
    (p x + p (fullFlip i x)) * (F (fullFlip i x) - F x)^2 ≤ Ent.turn p F i :=
  turn_pair p F hp x i
example : Ent.H p (fun x => F x^2) ≤ (I.card:ℝ) * p₀⁻¹ *
    ∑ i ∈ I, ∑ x, p x * (F (fullFlip i x) - F x)^2 :=
  terminal_card p I τ F hp hn h₀ hs
example : Ent.H p (fun x => F x^2) ≤ 2 * ((n:ℝ)+1) * p₀⁻¹ *
    ∑ i ∈ I, ∑ x, p x * (F (fullFlip i x) - F x)^2 :=
  terminal_strong p I τ F hp hn h₀ hN hs
example : Ent.H p (fun x => F x^2) ≤ 2 * ((n:ℝ)+1) * (p₀^2)⁻¹ *
    ∑ i ∈ I, ∑ x, p x * (F (fullFlip i x) - F x)^2 :=
  terminal p I τ F hp hn h₀ hN hs
end
section
open IsingStability.Stopped IsingStability.Stopped.Wing
variable {Ω : Type} [Fintype Ω] (p q f : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i,p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hnq : ∑ i,q i = 1)
    (hf : ∀ i, 0 ≤ f i) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
example {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) : 0 ≤ Ent.cost m t := Ent.cost_nn hm ht
example (m : ℝ) : (∑ i, p i * Ent.cost m (f i)) =
    Ent.H p f + Ent.cost m (∑ i, p i * f i) := Ent.cost_eq p f hn m
example (hr : ∀ i, p i ≤ C*q i) : Ent.H p f ≤ C * Ent.H q f :=
  Ent.compare p q f hp hn hq hnq hf hC hr
variable {V : Type} [Fintype V] [DecidableEq V] (I : Finset V) (F : Spin V → ℝ)
    (u v : Spin V → ℝ) (hu : ∀ i, 0 ≤ u i) (hnu : ∑ i,u i = 1)
    (hv : ∀ i, 0 ≤ v i) (hnv : ∑ i,v i = 1)
example (i : V) (hs : ∀ x y, 0 < u x → 0 < u y → ∀ j, j ≠ i → x j = y j) :
    Ent.H u (fun x => F x^2) ≤ 2 * grad u F i := Ent.bernoulli u F i hu hnu hs
example (hr : ∀ x, u x ≤ C * v x) (hs : ∀ x, v x ≤ D * u x)
    (hprod : Ent.H v (fun x => F x ^ 2) ≤ 2 * ∑ i ∈ I, grad v F i) :
    Ent.H u (fun x => F x ^ 2) ≤ (2 * C * D) * ∑ i ∈ I, grad u F i :=
  Ent.perturb u v I F hu hnu hv hnv hC hD hr hs hprod
variable {d L : ℕ} (h β : ℝ) (S : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
    (G : Spin (TorusSite d L) → ℝ)
example {A : Finset (TorusSite d L)} (ha : A ⊆ S) (x y : Spin (TorusSite d L)) :
    pin 0 h β S τ (Ent.cross A x y) * pin 0 h β S τ (Ent.cross A y x) =
      pin 0 h β S τ x * pin 0 h β S τ y := Ent.cross_symm h β S τ ha x y
example {A B : Finset (TorusSite d L)} (ha : A ⊆ S) (hd : Disjoint A B)
    (a : Spin ↥A) (b : Spin ↥B) :
    let w := pin 0 h β S τ
    Ent.mass w (fun z => (view A z,view B z)) (a,b) =
      Ent.mass w (view A) a * Ent.mass w (view B) b := Ent.independent h β S τ ha hd a b
example : Ent.H (pin 0 h β S τ) (fun x => G x ^ 2) ≤
    2 * ∑ i ∈ S, grad (pin 0 h β S τ) G i := Ent.product h β S τ G
example : Geo.P (Test 0 h β) S 2 := Ent.product_tensor h β S
end


section
open IsingStability.Stopped
variable {d L M m n a i : ℕ} {I J : Finset (TorusSite d L)} {j : Fin d} {p b : ℝ}
  {s : Fin d → ℕ}
  {Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}

example {u v t : ℕ} (ht : t ≤ L) (hu : u < L) (hv : v < L) :
    Geo.cyclic L (Geo.roll L t u) (Geo.roll L t v) = Geo.cyclic L u v :=
  Geo.roll_dist ht hu hv
example (x y : TorusSite d L) : coordDist (x j) (y j) ≤ torusDepth x y := Geo.depth x y j
example : Geo.Arc I j L := Geo.full I j
example (hI : ∀ j, Geo.Arc I j (s j)) (hm : ∀ j, s j ≤ m) :
    I.card ≤ m^d := Geo.card_box hI hm
example : Geo.width 256 = 2 := by
  have hl := Nat.le_sqrt.mpr (show 16*16 ≤ 256 by decide)
  have hu := Nat.sqrt_lt.mpr (show 256 < 17*17 by decide)
  unfold Geo.width
  omega
example : Geo.width 575 = 2 := by
  have hl := Nat.le_sqrt.mpr (show 23*23 ≤ 575 by decide)
  have hu := Nat.sqrt_lt.mpr (show 575 < 24*24 by decide)
  unfold Geo.width
  omega
example : Geo.width 576 = 3 := by
  have hl := Nat.le_sqrt.mpr (show 24*24 ≤ 576 by decide)
  have hu := Nat.sqrt_lt.mpr (show 576 < 25*25 by decide)
  unfold Geo.width
  omega
example (hi : i < m.sqrt) : 8*(Geo.off m i + Geo.width m) ≤ m := Geo.budget hi
example (hl : 256 ≤ L) : Geo.Split I j L := Geo.cycle hl
example (hm : 256 ≤ m) (hs : 4*m ≤ 3*L) (ha : Geo.Arc I j m) :
    Geo.Split I j m := Geo.interval hm hs ha
example (W : TorusSite d L → ℝ) {X Y : ℕ → Finset (TorusSite d L)}
    (hw : ∀ x, 0 ≤ W x) (hD : ∀ i < n, Disjoint (X i) (Y i))
    (hU : ∀ i k, i < k → k < n → ∀ x ∈ I, x ∉ X i → x ∉ Y i → x ∉ X k → x ∉ Y k → False) :
    ∑ i ∈ Finset.range n, ((∑ x ∈ I \ X i, W x) + (∑ x ∈ I \ Y i, W x)) ≤
      (n+1 : ℝ) * ∑ x ∈ I, W x := Geo.load hw hD hU
example {r : ℝ} (hr : 16 ≤ r) :
    (1-1/r)/(1-2*(1/r)) * (r+1) ≤ r * Real.exp (3/r) := Geo.one_rate hr
example (ha : 0 < a) (hm : (8*(n*a))^2 ≤ m) : n ≤ Geo.width m / a := Geo.nscale ha hm
example (hp : 0 < p) (ha : 0 < a) :
    ∃ M : ℕ, 256 ≤ M ∧ ∀ m ≥ M, ∀ u : ℕ, u ≤ m^d →
      Real.exp ((u:ℝ)^2/(4*p^2)*(1/2)^(Geo.width m / a))-1 ≤ 1/(m.sqrt:ℝ) :=
  Geo.cutoff d hp ha
example (hM : 256 ≤ M) (hm : M ≤ m) :
    3/(m.sqrt:ℝ) + Geo.weight M (3*m/4) ≤ Geo.weight M m := Geo.weight_drop hM hm
example (hp : 0 < s j) : (∑ i, Geo.child s j i) < ∑ i, s i := Geo.shorter hp
example (hM : 256 ≤ M) (hb : 0 < b) (hm : M ≤ s j) :
    Real.exp (3/((s j).sqrt:ℝ)) * Geo.cost M b (Geo.child s j) ≤ Geo.cost M b s :=
  Geo.cost_step hM hb hm
example (hb : 0 < b) :
    Geo.cost M b s ≤ b * Real.exp ((d:ℝ)*(28/Real.sqrt M)) := Geo.cost_high M hb s
example (hd : 0 < d) (hp : 0 < p) (ha : 0 < a)
    (base : ℕ → ℝ) (hb : ∀ n, 0 < base n) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L →
      ∀ T : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop,
      (∀ I A W, T I A W → ∀ x, 0 ≤ W x) →
      (∀ I n, I.card ≤ n → Geo.P T I (base n)) →
      Geo.Step p a T → ∀ I, Geo.P T I C := Geo.uniform hd hp ha base hb
end
section
open IsingStability.Stopped
variable {d L a : ℕ}
example {n : ℕ} {ε : ℝ} (I : Finset (TorusSite d L)) (hi : I.Nonempty)
    (he' : ε < 1/2) (hex : Real.exp ((I.card:ℝ)^2/(4*(1/6:ℝ)^2)*(1/2)^n)-1 ≤ ε) :
    0 < n := Geo.positive_n I hi he' hex
example {T : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}
    (hs : Geo.Direct a T) : Geo.Step (1/6) a T := Geo.direct_step hs
example (hd : 0 < d) (ha : 0 < a) (base : ℕ → ℝ) (hb : ∀ n, 0 < base n) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L →
      ∀ T : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop,
      (∀ I A W, T I A W → ∀ x, 0 ≤ W x) →
      (∀ I n, I.card ≤ n → Geo.P T I (base n)) →
      Geo.Direct a T → ∀ I, Geo.P T I C := Geo.direct hd ha base hb
end
section
open IsingStability.Stopped
variable {d L a n : ℕ}
example : Geo.explicit 1 1 = 270400 := by
  have h₁ : Nat.log2 5 = 2 := by
    have h := (Nat.le_log2 (by decide : 5 ≠ 0)).mpr (by decide : 2^2 ≤ 5)
    have h' := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by decide : 5 < 2^3)
    omega
  have h₂ : Nat.log2 8 = 3 := by
    have h := (Nat.le_log2 (by decide : 8 ≠ 0)).mpr (by decide : 2^3 ≤ 8)
    have h' := (Nat.log2_lt (by decide : 8 ≠ 0)).mpr (by decide : 8 < 2^4)
    omega
  norm_num [Geo.explicit,Geo.border,Geo.block,Geo.firstLog,h₁,h₂]
example (hd : 0 < d) (hn : Geo.border d a ≤ n) :
    9*(16*a*n)^(4*d+1) ≤ 2^n := Geo.tail hd hn
example (hd : 0 < d) (ha : 0 < a) (m : ℕ) (hm : Geo.explicit d a ≤ m)
    (u : ℕ) (hu : u ≤ m^d) :
    Real.exp ((u:ℝ)^2/(4*(1/6:ℝ)^2)*(1/2)^(Geo.width m / a))-1 ≤ 1/(m.sqrt:ℝ) :=
  Geo.explicit_small hd ha m hm u hu
example (hd : 0 < d) (ha : 0 < a)
    {T : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}
    (hn : ∀ I A W, T I A W → ∀ x, 0 ≤ W x) {b : ℝ} (hb : 0 < b)
    (ht : ∀ I : Finset (TorusSite d L), I.card ≤ (Geo.explicit d a)^d → Geo.P T I b)
    (hs : Geo.Direct a T) (I : Finset (TorusSite d L)) :
    Geo.P T I (b * Real.exp ((d:ℝ)*(28/Real.sqrt (Geo.explicit d a)))) :=
  Geo.direct_explicit hd ha hn hb ht hs I
example (hd : 0 < d) (ha : 0 < a) (base : ℕ → ℝ) (hb : ∀ n, 0 < base n) :
    ∀ L : ℕ, 3 ≤ L →
      ∀ T : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop,
      (∀ I A W, T I A W → ∀ x, 0 ≤ W x) →
      (∀ I n, I.card ≤ n → Geo.P T I (base n)) →
      Geo.Direct a T → ∀ I, Geo.P T I
        (base ((Geo.explicit d a)^d) * Real.exp ((d:ℝ)*(28/Real.sqrt (Geo.explicit d a)))) :=
  Geo.direct_bound hd ha base hb
end


section
variable {V : Type} [Fintype V] [DecidableEq V] (K : V → V → ℝ) (S : Finset V) (g h : V → ℝ)
  (hs : ∀ i j, K i j = K j i) (hd : ∀ i, K i i = 0) (hk : ∀ i j, 0 ≤ K i j)
  {i o : V} (hi : i ∈ S) (ho : o ∈ S)
example {u v w k : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u*v ≤ w^2) (hn : 0 ≤ k) :
    ∃ H : ℝ, 0 < H ∧ 1+k*(1-w/u) ≤ H ∧ 1+k*(1-w/v) ≤ H⁻¹ :=
  DSS.odds_shift hu hv hw h hn
example (hn : ∀ i ∈ S, 0 ≤ h i) :
    0 ≤ DSS.mag K S (g+h) o + DSS.mag K S (-g+h) o ∧
    DSS.mag K S (g+h) o + DSS.mag K S (-g+h) o ≤ 2 * DSS.mag K S h o :=
  DSS.dss K S hs hd hk h hn g o ho
example :
    0 ≤ (DSS.cond K S g i true o - DSS.cond K S g i false o)/2 ∧
    (DSS.cond K S g i true o - DSS.cond K S g i false o)/2 ≤ DSS.pair K S 0 i o :=
  DSS.influence K S g hs hd hk hi ho
example :
    0 ≤ DSS.covariance K S g i o ∧ DSS.covariance K S g i o ≤
      (1-(DSS.mag K S g i)^2) * DSS.pair K S 0 i o :=
  DSS.scaled_cov K S g hs hd hk hi ho
example : |DSS.covariance K S g i o| ≤ DSS.pair K S 0 i o :=
  DSS.abs_cov K S g hs hd hk hi ho
example {R A B C : ℝ} (ha : 0 < A) (hr : 0 ≤ R) (hu : R < 1)
    (ht : ∀ q : ℝ, 0 < q → q * |C-A*B| ≤ (B+q*C)*(1+q*A)*R) :
    (1-R)^2 * C ≤ (1+R)^2 * (A*B) ∧ (1-R)^2 * (A*B) ≤ (1+R)^2 * C :=
  DSS.optimize ha hr hu ht
end
section
open IsingStability.Stopped.Susc.Free.SL
variable {d L r : ℕ} {J h β : ℝ} (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
  (I : Finset (TorusSite d L)) (τ z : Spin (TorusSite d L)) (i j : ↥I)
  (g : ↥(bdAll d L) → ℝ) (a b : ↥(bdAll d L))
  (ht : test d r (β*J) < 1)
example :
    0 ≤ DSS.spinCov (frozenGibbs J h β I τ) i j ∧
    DSS.spinCov (frozenGibbs J h β I τ) i j ≤
      (1-(∑ x, frozenGibbs J h β I τ x * spinSign (x j))^2) * Susc.corr J β i.val j.val :=
  DSS.frozen_scaled h hl hJ hb I τ i j
example (hne : i ≠ j) :
    |(∑ x, frozenGibbs J h β I τ x * (spinSign (x i) * spinSign (x j))) -
      (∑ x, frozenGibbs J h β I τ x * spinSign (x i)) *
      (∑ x, frozenGibbs J h β I τ x * spinSign (x j))| ≤ Susc.corr J β i.val j.val :=
  DSS.frozen_bound h hl hJ hb I τ i j hne
example (w : Spin ↥(bdAll d L)) :
    DSS.swing (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) w a b ≤
      Susc.corr J β a.val b.val :=
  DSS.periodic_swing hl hJ hb g w a b
example (w : Spin ↥I) : DSS.swing (frozenGibbs J h β I τ) w i j ≤ Susc.corr J β i.val j.val :=
  DSS.frozen_swing h hl hJ hb I τ w i j
example (w : Spin ↥(bdAll d L)) :
    ∑ k, DSS.swing (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) w k b ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  DSS.periodic_row hl hJ hb ht g w b
example (w : Spin ↥I) :
    ∑ k, DSS.swing (frozenGibbs J h β I τ) w k j ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  DSS.frozen_row h hl hJ hb ht I τ w j
example :
    ∑ k, |DSS.spinCov (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) k b| ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  DSS.periodic_cov_row hl hJ hb ht g b
example :
    ∑ k, |DSS.spinCov (frozenGibbs J h β I τ) k j| ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  DSS.frozen_cov_row h hl hJ hb ht I τ j
example {a b : TorusSite d L} (ha : a ∈ I) (hb' : b ∈ I) (hn : a ≠ b)
    (hr : Susc.corr J β a b ≤ 1/2) :
    |Real.log (Wing.two (Wing.pin J h β I τ) z a b) -
      Real.log (Wing.one (Wing.pin J h β I τ) z a * Wing.one (Wing.pin J h β I τ) z b)| ≤
      8 * Susc.corr J β a b :=
  DSS.uniform_log hl hJ hb I τ z ha hb' hn hr
end

