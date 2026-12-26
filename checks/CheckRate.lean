import Dual28Defs
import Dual28Geom
import Peierls28Graph
import Rate28Defs
import Rate28Colors
import Rate28Local
import Rate28Scalar
import Rate28Shell
import Sweep28Pair
import Sweep28Projection
import Dual28Parity
import Dual28Trail
import Dual28Wall
import Dual28Paint
import Dual28Valid
import Dual28Detect
import Peierls28Bridge
import Peierls28Lift
import Peierls28Weight
import Rate28Cone
import Rate28Log
import Sweep28List
import Sweep28
import Rate28Pair
import Peierls28Length
import Peierls28Sum
import Peierls28Order
import Rate28Filter
import Rate28Gap
import Sweep28Conditional
import Peierls28Ends
import Rate28Time
import Rate28SharpLog
import Rate28Sharp
import Rate28All
import Rate28MSW

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Susc.Rate.Obs
#print IsingStability.Stopped.Susc.Rate.ip
#print IsingStability.Stopped.Susc.Rate.P
#print IsingStability.Stopped.Susc.Rate.Centered
#print IsingStability.Stopped.Susc.Rate.sweep
#print IsingStability.Stopped.Susc.Rate.B
#print IsingStability.Stopped.Susc.Rate.rho
#print IsingStability.Stopped.Susc.Rate.C
#print IsingStability.Stopped.Susc.Rate.Complete
#print IsingStability.Stopped.Susc.Rate.obs
#print IsingStability.Stopped.Susc.Rate.dye
#print IsingStability.Stopped.Susc.Rate.shade
#print IsingStability.Stopped.Susc.Rate.scan
#print IsingStability.Stopped.Susc.Rate.near
#print IsingStability.Stopped.Susc.Rate.band
#print IsingStability.Stopped.Susc.Rate.pair
#print IsingStability.Stopped.Susc.Rate.U
#print IsingStability.Stopped.Susc.Rate.V
#print IsingStability.Stopped.Susc.Rate.T
#print IsingStability.Stopped.Susc.Rate.Kcrit
#print IsingStability.Stopped.Susc.Free.Pei.Candidates
#print IsingStability.Stopped.Susc.Free.Pei.crossed
#print IsingStability.Stopped.MSWInput
#print IsingStability.Stopped.slowScale
#check IsingStability.Stopped.Susc.Free.Pei.candidates_spec
#check IsingStability.Stopped.Susc.Free.Pei.candidates_card
#check IsingStability.Stopped.Susc.Free.Pei.pt_eq
#check IsingStability.Stopped.Susc.Free.Pei.pt_repr
#check IsingStability.Stopped.Susc.Free.Pei.tip_h
#check IsingStability.Stopped.Susc.Free.Pei.tip_v
#check IsingStability.Stopped.Susc.Free.Pei.pt_cube
#check IsingStability.Stopped.Susc.Free.Pei.next_ne
#check IsingStability.Stopped.Susc.Free.Pei.arc_eq
#check IsingStability.Stopped.Susc.Free.Pei.arc_x
#check IsingStability.Stopped.Susc.Free.Pei.next_x
#check IsingStability.Stopped.Susc.Free.Pei.log_twin
#check IsingStability.Stopped.Susc.Free.Pei.corr_mono
#check IsingStability.Stopped.Susc.Free.Pei.corr_embedded
#check IsingStability.Stopped.Susc.Rate.sweep_nil
#check IsingStability.Stopped.Susc.Rate.sweep_cons
#check IsingStability.Stopped.Susc.Rate.sweep_append
#check IsingStability.Stopped.Susc.Rate.dye_lt
#check IsingStability.Stopped.Susc.Rate.edge_dye
#check IsingStability.Stopped.Susc.Rate.shade_ne
#check IsingStability.Stopped.Susc.Rate.mem_layer
#check IsingStability.Stopped.Susc.Rate.scan_complete
#check IsingStability.Stopped.Susc.Rate.Local.mono
#check IsingStability.Stopped.Susc.Rate.Local.smul_sub
#check IsingStability.Stopped.Susc.Rate.local_obs
#check IsingStability.Stopped.Susc.Rate.near_obs
#check IsingStability.Stopped.Susc.Rate.fixed_of_local
#check IsingStability.Stopped.Susc.Rate.local_update
#check IsingStability.Stopped.Susc.Rate.band_update
#check IsingStability.Stopped.Susc.Rate.ip_obs
#check IsingStability.Stopped.Susc.Rate.obs_unit
#check IsingStability.Stopped.Susc.Rate.obs_centered
#check IsingStability.Stopped.Susc.Rate.T_exact
#check IsingStability.Stopped.Susc.Rate.T_grow
#check IsingStability.Stopped.Susc.Rate.rounded
#check IsingStability.Stopped.Susc.Rate.two_dim
#check IsingStability.Stopped.Susc.Rate.shell_far
#check IsingStability.Stopped.Susc.Rate.shell_card
#check IsingStability.Stopped.Susc.Rate.distant
#check IsingStability.Stopped.Susc.Rate.ip_symm
#check IsingStability.Stopped.Susc.Rate.ip_left_add
#check IsingStability.Stopped.Susc.Rate.ip_left_sub
#check IsingStability.Stopped.Susc.Rate.ip_left_smul
#check IsingStability.Stopped.Susc.Rate.ip_right_add
#check IsingStability.Stopped.Susc.Rate.ip_right_sub
#check IsingStability.Stopped.Susc.Rate.ip_right_smul
#check IsingStability.Stopped.Susc.Rate.ip_zero_left
#check IsingStability.Stopped.Susc.Rate.ip_zero_right
#check IsingStability.Stopped.Susc.Rate.ip_diag
#check IsingStability.Stopped.Susc.Rate.ip_nonneg
#check IsingStability.Stopped.Susc.Rate.ip_cauchy
#check IsingStability.Stopped.Susc.Rate.centered_zero
#check IsingStability.Stopped.Susc.Rate.centered_add
#check IsingStability.Stopped.Susc.Rate.centered_sub
#check IsingStability.Stopped.Susc.Rate.centered_smul
#check IsingStability.Stopped.Susc.Rate.len_nonneg
#check IsingStability.Stopped.Susc.Rate.len_sq
#check IsingStability.Stopped.Susc.Rate.len_sub
#check IsingStability.Stopped.Susc.Rate.P_add
#check IsingStability.Stopped.Susc.Rate.P_sub
#check IsingStability.Stopped.Susc.Rate.P_smul
#check IsingStability.Stopped.Susc.Rate.P_one
#check IsingStability.Stopped.Susc.Rate.Q_sub
#check IsingStability.Stopped.Susc.Rate.outside_loss
#check IsingStability.Stopped.Susc.Rate.P_comm
#check IsingStability.Stopped.Susc.Rate.P_flip
#check IsingStability.Stopped.Susc.Rate.P_idem
#check IsingStability.Stopped.Susc.Rate.P_symm
#check IsingStability.Stopped.Susc.Rate.P_centered
#check IsingStability.Stopped.Susc.Rate.P_diag
#check IsingStability.Stopped.Susc.Rate.Q_diag
#check IsingStability.Stopped.Susc.Rate.loss
#check IsingStability.Stopped.Susc.Rate.P_short
#check IsingStability.Stopped.Susc.Rate.Q_short
#check IsingStability.Stopped.Susc.Rate.Q_P_self
#check IsingStability.Stopped.Susc.Rate.Q_P_bound
#check IsingStability.Stopped.Susc.Rate.energy_residual
#check IsingStability.Stopped.Susc.Free.Pei.hit_sdiff
#check IsingStability.Stopped.Susc.Free.Pei.xor_collect
#check IsingStability.Stopped.Susc.Free.Pei.parity_sdiff
#check IsingStability.Stopped.Susc.Free.Pei.single_arc
#check IsingStability.Stopped.Susc.Free.Pei.parity_witness
#check IsingStability.Stopped.Susc.Free.Pei.erase_arc
#check IsingStability.Stopped.Susc.Free.Pei.trail_insert
#check IsingStability.Stopped.Susc.Free.Pei.trail_aux
#check IsingStability.Stopped.Susc.Free.Pei.closed_trail
#check IsingStability.Stopped.Susc.Free.Pei.touched_of_diff
#check IsingStability.Stopped.Susc.Free.Pei.wall_exists
#check IsingStability.Stopped.Susc.Free.Pei.hit_eq
#check IsingStability.Stopped.Susc.Free.Pei.wall_closed
#check IsingStability.Stopped.Susc.Free.Pei.wall_resid
#check IsingStability.Stopped.Susc.Free.Pei.hor_off
#check IsingStability.Stopped.Susc.Free.Pei.ver_off
#check IsingStability.Stopped.Susc.Free.Pei.paint_right
#check IsingStability.Stopped.Susc.Free.Pei.paint_step
#check IsingStability.Stopped.Susc.Free.Pei.paint_h
#check IsingStability.Stopped.Susc.Free.Pei.paint_v
#check IsingStability.Stopped.Susc.Free.Pei.paint_top
#check IsingStability.Stopped.Susc.Free.Pei.paint_side
#check IsingStability.Stopped.Susc.Free.Pei.closed_valid
#check IsingStability.Stopped.Susc.Free.Pei.axis_cross
#check IsingStability.Stopped.Susc.Free.Pei.right_cross
#check IsingStability.Stopped.Susc.Free.Pei.left_cross
#check IsingStability.Stopped.Susc.Free.Pei.x_reach
#check IsingStability.Stopped.Susc.Free.Pei.enclosed_candidate
#check IsingStability.Stopped.Susc.Free.Pei.detect_aux
#check IsingStability.Stopped.Susc.Free.Pei.detect
#check IsingStability.Stopped.Susc.Free.Pei.read_some
#check IsingStability.Stopped.Susc.Free.Pei.read_other
#check IsingStability.Stopped.Susc.Free.Pei.rel_plus
#check IsingStability.Stopped.Susc.Free.Pei.rel_minus
#check IsingStability.Stopped.Susc.Free.Pei.primal_ne
#check IsingStability.Stopped.Susc.Free.Pei.rel_ne
#check IsingStability.Stopped.Susc.Free.Pei.read_mask
#check IsingStability.Stopped.Susc.Free.Pei.crossed_card
#check IsingStability.Stopped.Susc.Free.Pei.length_le
#check IsingStability.Stopped.Susc.Free.Pei.pad_coord
#check IsingStability.Stopped.Susc.Free.Pei.pad_inj
#check IsingStability.Stopped.Susc.Free.Pei.pad_cube
#check IsingStability.Stopped.Susc.Free.Pei.pad_move
#check IsingStability.Stopped.Susc.Free.Pei.padIndex_inj
#check IsingStability.Stopped.Susc.Free.Pei.padLabel_inj
#check IsingStability.Stopped.Susc.Free.Pei.pad_H
#check IsingStability.Stopped.Susc.Free.Pei.pad_q
#check IsingStability.Stopped.Susc.Free.Pei.planar_lift
#check IsingStability.Stopped.Susc.Free.Pei.edge_minus
#check IsingStability.Stopped.Susc.Free.Pei.edge_plus
#check IsingStability.Stopped.Susc.Free.Pei.change_log
#check IsingStability.Stopped.Susc.Free.Pei.part_nonneg
#check IsingStability.Stopped.Susc.Free.Pei.mass_total_pos
#check IsingStability.Stopped.Susc.Free.Pei.log_nonneg
#check IsingStability.Stopped.Susc.Free.Pei.contour_bound
#check IsingStability.Stopped.Susc.Rate.in_layer
#check IsingStability.Stopped.Susc.Rate.one_layer
#check IsingStability.Stopped.Susc.Rate.six_layers
#check IsingStability.Stopped.Susc.Rate.propagate
#check IsingStability.Stopped.Susc.Rate.affine_layer
#check IsingStability.Stopped.Susc.Rate.log_scale
#check IsingStability.Stopped.Susc.Rate.scale_gap
#check IsingStability.Stopped.Susc.Rate.amplification
#check IsingStability.Stopped.Susc.Rate.sweep_add
#check IsingStability.Stopped.Susc.Rate.sweep_sub
#check IsingStability.Stopped.Susc.Rate.sweep_smul
#check IsingStability.Stopped.Susc.Rate.complete_reverse
#check IsingStability.Stopped.Susc.Rate.sweep_adj
#check IsingStability.Stopped.Susc.Rate.sweep_centered
#check IsingStability.Stopped.Susc.Rate.losses
#check IsingStability.Stopped.Susc.Rate.nbr_sum
#check IsingStability.Stopped.Susc.Rate.nbr_sq
#check IsingStability.Stopped.Susc.Rate.sweep_energy
#check IsingStability.Stopped.Susc.Rate.rho_pos
#check IsingStability.Stopped.Susc.Rate.sweep_contraction
#check IsingStability.Stopped.Susc.Rate.B_add
#check IsingStability.Stopped.Susc.Rate.B_sub
#check IsingStability.Stopped.Susc.Rate.B_smul
#check IsingStability.Stopped.Susc.Rate.C_add
#check IsingStability.Stopped.Susc.Rate.C_sub
#check IsingStability.Stopped.Susc.Rate.C_smul
#check IsingStability.Stopped.Susc.Rate.B_pair
#check IsingStability.Stopped.Susc.Rate.B_symm
#check IsingStability.Stopped.Susc.Rate.B_positive
#check IsingStability.Stopped.Susc.Rate.B_centered
#check IsingStability.Stopped.Susc.Rate.C_symm
#check IsingStability.Stopped.Susc.Rate.C_centered
#check IsingStability.Stopped.Susc.Rate.C_form
#check IsingStability.Stopped.Susc.Rate.B_contraction
#check IsingStability.Stopped.Susc.Rate.C_contraction
#check IsingStability.Stopped.Susc.Rate.C_zero
#check IsingStability.Stopped.Susc.Rate.V_next
#check IsingStability.Stopped.Susc.Rate.U_next
#check IsingStability.Stopped.Susc.Rate.U_start
#check IsingStability.Stopped.Susc.Rate.U_rec
#check IsingStability.Stopped.Susc.Rate.energy_step
#check IsingStability.Stopped.Susc.Rate.pair_energy
#check IsingStability.Stopped.Susc.Rate.pair_centered
#check IsingStability.Stopped.Susc.Rate.pair_bound
#check IsingStability.Stopped.Susc.Free.Pei.previous_inj
#check IsingStability.Stopped.Susc.Free.Pei.previous_iff
#check IsingStability.Stopped.Susc.Free.Pei.boundary_card
#check IsingStability.Stopped.Susc.Free.Pei.two_exits
#check IsingStability.Stopped.Susc.Free.Pei.admissible_length
#check IsingStability.Stopped.Susc.Free.Pei.sum_eval
#check IsingStability.Stopped.Susc.Free.Pei.sum_bound
#check IsingStability.Stopped.Susc.Free.Pei.batch_nonneg
#check IsingStability.Stopped.Susc.Free.Pei.batch_bound
#check IsingStability.Stopped.Susc.Free.Pei.cover
#check IsingStability.Stopped.Susc.Free.Pei.bad_bound
#check IsingStability.Stopped.Susc.Free.Pei.obs_eq
#check IsingStability.Stopped.Susc.Free.Pei.planar_bound
#check IsingStability.Stopped.Susc.Free.Pei.uniform_bound
#check IsingStability.Stopped.Susc.Free.Pei.magnetization
#check IsingStability.Stopped.Susc.Free.Pei.explicit_order
#check IsingStability.Stopped.Susc.Free.Pei.upper_bound
#check IsingStability.Stopped.Susc.Free.Pei.finite
#check IsingStability.Stopped.Susc.Free.Pei.real_critical
#check IsingStability.Stopped.Susc.Free.Pei.sharp_region
#check IsingStability.Stopped.Susc.Free.Pei.finite_torus
#check IsingStability.Stopped.Susc.Rate.filter_eval
#check IsingStability.Stopped.Susc.Rate.filter_bound
#check IsingStability.Stopped.Susc.Rate.cor_decay
#check IsingStability.Stopped.Susc.Rate.power_test
#check IsingStability.Stopped.Susc.Rate.charged_quadratic
#check IsingStability.Stopped.Susc.Rate.quadratic
#check IsingStability.Stopped.Susc.Rate.critical_spectral
#check IsingStability.Stopped.Susc.Rate.internal_msw
#check IsingStability.Stopped.Susc.Rate.sweep_one
#check IsingStability.Stopped.Susc.Rate.C_one
#check IsingStability.Stopped.Susc.Rate.P_formula
#check IsingStability.Stopped.Susc.Rate.P_range
#check IsingStability.Stopped.Susc.Rate.P_test
#check IsingStability.Stopped.Susc.Rate.B_cauchy
#check IsingStability.Stopped.Susc.Rate.C_constant_growth
#check IsingStability.Stopped.Susc.Free.Pei.zero_coupling
#check IsingStability.Stopped.Susc.Free.Pei.finite_iff
#check IsingStability.Stopped.Susc.Free.Pei.ordered_iff
#check IsingStability.Stopped.Susc.Free.Pei.real_bounds
#check IsingStability.Stopped.Susc.Free.Pei.nonsummable
#check IsingStability.Stopped.Susc.Rate.proposition64
#check IsingStability.Stopped.Susc.Rate.quadratic_distance
#check IsingStability.Stopped.Susc.Rate.quadratic_error
#check IsingStability.Stopped.Susc.Rate.no_poly
#check IsingStability.Stopped.Susc.Rate.log_extra
#check IsingStability.Stopped.Susc.Rate.log_two
#check IsingStability.Stopped.Susc.Rate.log_volume
#check IsingStability.Stopped.Susc.Rate.small_scale
#check IsingStability.Stopped.Susc.Rate.extra_growth
#check IsingStability.Stopped.Susc.Rate.extra_power
#check IsingStability.Stopped.Susc.Rate.sharp_log
#check IsingStability.Stopped.Susc.Rate.all_sides
#check IsingStability.Stopped.Susc.Rate.full_gap
#check IsingStability.Stopped.Susc.Rate.full_time
#check IsingStability.Stopped.Susc.Rate.full_distance
#check IsingStability.Stopped.Susc.Rate.full_error
#check IsingStability.Stopped.Susc.Rate.same_scale
#check IsingStability.Stopped.Susc.Rate.threshold_scale
#check IsingStability.Stopped.Susc.Rate.phase_iff
#check IsingStability.Stopped.Susc.Rate.uniform_gap
#check IsingStability.Stopped.Susc.Rate.msw
#check IsingStability.Stopped.Susc.Rate.uniform_time
#check IsingStability.Stopped.Susc.Rate.fails_both

section
open IsingStability.Stopped.Susc IsingStability.Stopped.Susc.Rate
open IsingStability.Stopped.Susc.Free.SL
variable {d L n r : ℕ} {J β κ t δ K : ℝ} {i j : TorusSite d L}
example (hl : 3 ≤ L) (h : j ∈ torusNbr i) : shade i ≠ shade j := shade_ne hl h
example : Complete (scan d L) := scan_complete d L
example (hl : 3 ≤ L) (hr : 2*(r+1)+1 ≤ L) : (Free.shell d r).card ≤ L^d :=
  shell_card d hl hr
example (hl : 3 ≤ L) (h : 6*n < torusDepth i j) :
    ip J β ((B J β (scan d L))^[n] (obs i)) (obs j) = Susc.corr J β i j :=
  (propagate hl J β h).2
example (hl : 3 ≤ L) (h : 6*n < torusDepth i j) :
    ip J β (U J β (scan d L) (obs i) n) (obs j) =
      T (2/rho d L J β-1) n * Susc.corr J β i j := (filter_eval hl J β h).2
example (hd : 1 ≤ d) (hl : 3 ≤ L) (h : 6*n < torusDepth i j) :
    T (2/rho d L J β-1) n * Susc.corr J β i j ≤ 1 := filter_bound hl J β hd h
example (hl : 32 ≤ L) : 6*(((L-1)/2-1)/6) < (L-1)/2 ∧ L ≤ 24*(((L-1)/2-1)/6) := by
  have := rounded hl
  dsimp at this
  omega
example (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    mswSpectralGap d L (β*J) ≤ 9216*(d:ℝ)^4*(Real.log L / L)^2 := quadratic hd hl hJ hb he
example (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    slowScale (Real.log 2 / (9216*(d:ℝ)^4)) L ≤ gibbsHalfTime d J 0 β κ L :=
  (proposition64 hd hl hJ hb hk he).1.trans (proposition64 hd hl hJ hb hk he).2
example (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hδ : 0 < δ) :
    slowScale (Real.log (1/δ) / (256*(d:ℝ)^4)) L ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ :=
  full_error hd hl hJ hb hk he hδ
example (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (ht : 0 ≤ t) :
    Real.exp (-(256*(d:ℝ)^4*(Real.log L / L)^2)*t) ≤ gibbsDistance d L J 0 β κ t :=
  full_distance hd hl hJ hb hk he ht
example (hd : 2 ≤ d) (hJ : 0 < J) : (criticalBeta d J).toReal * J = Kcrit d :=
  threshold_scale hd hJ
example (hd : 2 ≤ d) : MSWInput d (Kcrit d) := msw hd
example (hd : 2 ≤ d) (hk : Kcrit d ≤ K) (hl : 3 ≤ L) :
    mswSpectralGap d L K ≤ 256*(d:ℝ)^4*(Real.log L / L)^2 := uniform_gap hd hk hl
example (hd : 2 ≤ d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Kcrit d ≤ β*J) (hl : 3 ≤ L) :
    slowScale (Real.log 2 / (256*(d:ℝ)^4)) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  uniform_time hd hJ hb hk he hl
example (hd : 2 ≤ d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Kcrit d ≤ β*J) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 β κ) ∧
    ¬ HasPolyTime d (classicalQuarterTime d J 0 β) := fails_both hd hJ hb hk he
end

section
open IsingStability.Stopped.Susc.Free
variable {d : ℕ} {J h β κ p : ℝ} [Weighted.Bath p]

example (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hα : 0 < Weighted.dephasingRate d J h β κ)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < (SL.criticalBeta d J).toReal → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    Weighted.FullTorusCharacterization d J h β (SL.criticalBeta d J).toReal κ (uInfinity d J h β) :=
  Weighted.transfer_characterization hd J h β _ κ hJ hb hk hα _ (Pei.finite_torus hd hJ hb hk hp hm hz)
end



section
open IsingStability.Stopped IsingStability.Stopped.Susc IsingStability.Stopped.Susc.Rate
variable {d L : ℕ} {J β : ℝ} {l : List (TorusSite d L)}
variable {f g : Obs d L}

example (hl : 3 ≤ L) (i : TorusSite d L) :
    P J β i (P J β i f) = P J β i f := P_idem hl J β i f

example (hl : 3 ≤ L) (i : TorusSite d L) :
    ip J β (P J β i f) g = ip J β f (P J β i g) := P_symm hl J β i f g

example (i j : TorusSite d L) (hn : j ∉ torusNbr i) :
    P J β i (P J β j f) = P J β j (P J β i f) := P_comm J β i j hn f

example (hl : 3 ≤ L) :
    energy J β f = ∑ i, len J β (Q J β i f)^2 := energy_residual hl J β f

example (hl : 3 ≤ L) :
    ip J β (sweep J β l f) g = ip J β f (sweep J β l.reverse g) := sweep_adj hl J β l f g

example (hl : 3 ≤ L) (hc : Complete l) :
    energy J β (sweep J β l f) ≤
      4 * (d : ℝ)^2 * (ip J β f f - ip J β (sweep J β l f) (sweep J β l f)) :=
  sweep_energy hl J β hc f

example (hd : 1 ≤ d) (hl : 3 ≤ L) (hc : Complete l) (hf : Centered J β f) :
    ip J β (sweep J β l f) (sweep J β l f) ≤
      (1 + mswSpectralGap d L (β*J) / (4*(d:ℝ)^2))⁻¹ * ip J β f f :=
  sweep_contraction hd hl hc hf

example (hd : 1 ≤ d) (hl : 3 ≤ L) (hc : Complete l) (hf : Centered J β f) :
    ip J β (B J β l f) (B J β l f) ≤ rho d L J β * ip J β f (B J β l f) :=
  B_contraction hd hl hc hf

example (hl : 3 ≤ L) : ip J β (C J β l f) g = ip J β f (C J β l g) :=
  C_symm hl J β l f g

example (hd : 1 ≤ d) (hl : 3 ≤ L) (hc : Complete l) (hf : Centered J β f) :
    ip J β (C J β l f) (C J β l f) ≤ ip J β f f := C_contraction hd hl hc hf

example (hl : 3 ≤ L) (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    P J β i f x =
      (gibbsProb J 0 β x * f x + gibbsProb J 0 β (fullFlip i x) * f (fullFlip i x)) /
        (gibbsProb J 0 β x + gibbsProb J 0 β (fullFlip i x)) := P_formula hl J β i f x

example (hl : 3 ≤ L) (i : TorusSite d L) :
    P J β i f = f ↔ ∀ x y : Spin (TorusSite d L), (∀ k, k ≠ i → x k = y k) → f x = f y :=
  P_range hl J β i f

example (hd : 1 ≤ d) (hl : 3 ≤ L) (hc : Complete l) (hf : Centered J β f) :
    ip J β (B J β l f) (B J β l f) ≤ rho d L J β * ip J β f (B J β l f) :=
  B_cauchy hd hl hc hf

example (hd : 1 ≤ d) (hl : 3 ≤ L) :
    ip J β (1 : Obs d L) 1 < ip J β (C J β l 1) (C J β l 1) :=
  C_constant_growth hd hl J β l

end


section
open IsingStability.Stopped IsingStability.Stopped.Susc.Free
open IsingStability.Stopped.Susc.Free.Pei
variable {A B : Finset Bond} {n k : ℕ} {x : PhaseSite 2 → Bool}
    {c : Cell} {d : Dir} (hx : ∀ z, z ∉ cube 2 n → x z = true) (ho : x 0 = false)

example : (Candidates n k).card ≤ k * 4^k := candidates_card n k
example (h : A ∈ Candidates n k) :
    A.card = k ∧ ∃ y : PhaseSite 2 → Bool, (∀ z, z ∉ cube 2 n → y z = true) ∧
      ∀ e : Bond, y e.1 ≠ y (tip e) ↔ e ∈ A := candidates_spec h
example (v : Cell) (a : Dir) :
    arc v a = arc c d ↔ (v = c ∧ a = d) ∨ (v = Pei.next c d ∧ a = rev d) :=
  arc_eq v c a d
example (h : B ⊆ A) (v : Cell) :
    parity (A \ B) v = (parity A v ^^ parity B v) := parity_sdiff h v
example (ha : Pei.Closed A) (hd : arc c d ∈ A) :
    ∃ w : List Dir, 0 < w.length ∧ draw c w ⊆ A ∧ (draw c w).card = w.length ∧
      Pei.Closed (A \ draw c w) ∧ Pei.Closed (draw c w) := closed_trail ha hd
example (hw : Wall x A) : Pei.Closed A := wall_closed hw
example (h : Touched n A) (hc : Pei.Closed A) (i j : ℤ) :
    ver A i j = (paint n A i j ^^ paint n A i (j+1)) := paint_v h hc i j
example (h : Touched n A) (hc : Pei.Closed A) : Pei.Valid n A := closed_valid h hc
example (w : List Dir) (e : Bond) (he : e ∈ draw c w) :
    c.1 ≤ e.1 0 + w.length := x_reach c w e he
example : ∃ k, 0 < k ∧ ∃ A ∈ Candidates n k, ∀ e ∈ A, x e.1 ≠ x (tip e) :=
  detect n x hx ho
end


section
open IsingStability.Stopped IsingStability.Stopped.Susc.Free
open IsingStability.Stopped.Susc.Free.Pei IsingStability.Stopped.Susc.Free.SL
variable {d n k : ℕ} {J β K h κ : ℝ} {A : Finset Bond}

example (ha : A ∈ Candidates n k) : k ≤ (H 2 n).card := length_le ha
example (hk : 0 < k) (ha : A ∈ Candidates n k) :
    ∃ j : ℕ, k = 2*(j+2) := admissible_length hk ha
example (hK : Real.log 8 ≤ 2*K) (ha : A ∈ Candidates n k) :
    ∑ x : Spin (SL.Vertex 2 n), part K A x ≤
      (1/8 : ℝ)^k * ∑ x : Spin (SL.Vertex 2 n), mass K x := contour_bound hK ha
example (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2*(j+2):ℕ) : ℝ) * (1/2 : ℝ)^(2*(j+2)) =
      7/18 - (7/18+(N:ℝ)/6)*(1/4 : ℝ)^N := sum_eval N
example (hK : Real.log 8 ≤ 2*K) (i : ↥(cube 2 n)) (hi : i.val = 0) :
    ∑ x : Spin (SL.Vertex 2 n), bad K i x ≤ (7/18)*∑ x : Spin (SL.Vertex 2 n), mass K x :=
  bad_bound hK i hi
example (hK : Real.log 8 ≤ 2*(β*J)) : 2/9 ≤ boxPlus 2 J β n :=
  planar_bound J β hK n
example (hd : 2 ≤ d) (hK : 0 ≤ β*J) : boxPlus 2 J β n ≤ boxPlus d J β n :=
  planar_lift hd J β hK n
example (hd : 2 ≤ d) (hK : Real.log 8 ≤ 2*(β*J)) :
    2/9 ≤ slabMStar d J β := magnetization hd hK
example (hd : 2 ≤ d) (hJ : 0 < J) :
    Real.log 8 / (2*J) ∈ orderedSet d J := explicit_order hd hJ
example (hd : 2 ≤ d) (hJ : 0 < J) :
    criticalBeta d J ≤ ENNReal.ofReal (Real.log 8 / (2*J)) := upper_bound hd hJ
example (hd : 2 ≤ d) (hJ : 0 < J) : criticalBeta d J ≠ ⊤ := Pei.finite hd hJ
example (hd : 2 ≤ d) (hJ : 0 < J) :
    IsGLB (orderedSet d J) (criticalBeta d J).toReal := real_critical hd hJ
example (hd : 0 < d) (hJ : 0 ≤ J) :
    criticalBeta d J ≠ ⊤ ↔ 2 ≤ d ∧ 0 < J := Pei.finite_iff hd hJ
example (hd : 0 < d) (hJ : 0 ≤ J) :
    (orderedSet d J).Nonempty ↔ 2 ≤ d ∧ 0 < J := Pei.ordered_iff hd hJ
example (hd : 2 ≤ d) (hJ : 0 < J) :
    0 < (criticalBeta d J).toReal ∧ (criticalBeta d J).toReal ≤ Real.log 8 / (2*J) :=
  real_bounds hd hJ
example (hd : 2 ≤ d) (hJ : 0 < J) :
    ¬Summable (G (d := d) ((criticalBeta d J).toReal * J)) := Pei.nonsummable hd hJ
example (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    IsingRegion d h β (criticalBeta d J).toReal := sharp_region hd hJ hb hk hp
example (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → β < (criticalBeta d J).toReal → MOResetConditions d J 0 β →
      MeanRelaxation (phaseMean d J 0 β)) :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (uInfinity d J h β) :=
  finite_torus hd hJ hb hk hp hm hz
end

