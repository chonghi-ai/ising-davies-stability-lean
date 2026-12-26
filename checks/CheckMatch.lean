import Bridge33
import Line33
import Gain33
import Last33
import Final33

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Cover.newArg
#print IsingStability.Stopped.Cover.lineTest
#print IsingStability.Stopped.Cover.Last.cost
#print IsingStability.Stopped.Cover.Last.load
#print IsingStability.Stopped.Cover.Last.arg
#print IsingStability.Stopped.Paper.CesaroPoint
#check IsingStability.Stopped.Paper.relax_iff
#check IsingStability.Stopped.Paper.main
#check IsingStability.Stopped.Paper.classical
#check IsingStability.Stopped.Paper.weighted
#check IsingStability.Stopped.Paper.cesaro
#check IsingStability.Stopped.Paper.opposite
#check IsingStability.Stopped.Cover.time_six
#check IsingStability.Stopped.Cover.new_arg_explicit
#check IsingStability.Stopped.Cover.new_arg_mem
#check IsingStability.Stopped.Cover.new_arg_gt_old
#check IsingStability.Stopped.Cover.load_line
#check IsingStability.Stopped.Cover.line_tanh
#check IsingStability.Stopped.Cover.line_iff
#check IsingStability.Stopped.Cover.line_interval
#check IsingStability.Stopped.Cover.line_boundary
#check IsingStability.Stopped.Cover.line_mix
#check IsingStability.Stopped.Cover.strict_witness
#check IsingStability.Stopped.Cover.arg_ratio
#check IsingStability.Stopped.Cover.beta_ratio
#check IsingStability.Stopped.Cover.log_five
#check IsingStability.Stopped.Cover.root_interval
#check IsingStability.Stopped.Cover.log_six
#check IsingStability.Stopped.Cover.old_interval
#check IsingStability.Stopped.Cover.new_interval
#check IsingStability.Stopped.Cover.old_artanh
#check IsingStability.Stopped.Cover.new_artanh
#check IsingStability.Stopped.Cover.tanh_gain
#check IsingStability.Stopped.Cover.beta_gain
#check IsingStability.Stopped.Cover.Last.cost_pos
#check IsingStability.Stopped.Cover.Last.witness
#check IsingStability.Stopped.Cover.Last.scalar
#check IsingStability.Stopped.Cover.Last.supported
#check IsingStability.Stopped.Cover.Last.difference_bound
#check IsingStability.Stopped.Cover.Last.extra_bound
#check IsingStability.Stopped.Cover.Last.one_step
#check IsingStability.Stopped.Cover.Last.tail
#check IsingStability.Stopped.Cover.Last.pair_bound
#check IsingStability.Stopped.Cover.Last.mixing
#check IsingStability.Stopped.Cover.Last.sharp
#check IsingStability.Stopped.Cover.Last.endpoint
#check IsingStability.Stopped.Cover.Last.gain
#check IsingStability.Stopped.Cover.Last.arg_mem
#check IsingStability.Stopped.Cover.Last.load_line
#check IsingStability.Stopped.Cover.Last.line_iff
#check IsingStability.Stopped.Cover.Last.line_mix
#check IsingStability.Stopped.Cover.Last.previous_boundary
#check IsingStability.Stopped.Cover.Last.interval
#check IsingStability.Stopped.Cover.Last.tanh_gain
#check IsingStability.Stopped.Cover.Last.arg_artanh
#check IsingStability.Stopped.Cover.Last.beta_gain
#check IsingStability.Stopped.Cover.Last.line_boundary

section
open IsingStability.Stopped.ClockGrid.Schedule.Origin IsingStability.Stopped.Susc.Free.SL
variable {d : ℕ} {J h β κ : ℝ} (hd : 0 < d) (hj : 0 < J) (hb : 0 ≤ β)
example (hk : 0 ≤ κ) :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (atTime hd hj.le hb h) :=
  Paper.main hd hj hb hk
example (hr : IsingRegion d h β (criticalBeta d J).toReal) :
    GapRelaxation (atTime hd hj.le hb h) := Paper.classical hd hj hb hr
example (hk : 0 ≤ κ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) :
    @Weighted.BathConclusions p ⟨p,rfl,hp,hp'⟩ d J h β κ (2*κ + 2*min p (1-p)*rateFloor d J h β) ∧
    @Weighted.FullTorusCharacterization p ⟨p,rfl,hp,hp'⟩ d J h β (criticalBeta d J).toReal κ
      (atTime hd hj.le hb h) := Paper.weighted hd hj hb hk p hp hp' ha
end
section
open IsingStability.Stopped.Paper
example {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
    (ρ σ : Block (Spin (TorusSite d L))) (hr : IsState ρ) (hs : IsState σ)
    (hp : ρ * globalParity d L = ρ) (hn : σ * globalParity d L = -σ) :
    ∃ x y, CesaroPoint (singleBathGen d L J β) ρ x ∧ CesaroPoint (singleBathGen d L J β) σ y ∧
      StationaryState (singleBathGen d L J β) x ∧ StationaryState (singleBathGen d L J β) y ∧
      matrixTrace _ (x * globalParity d L) = 1 ∧ matrixTrace _ (y * globalParity d L) = -1 ∧ x ≠ y := opposite hl J β ρ σ hr hs hp hn
end
section
open IsingStability.Stopped.Cover Real
example (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J) (hb : 0 ≤ β) :
    lineTest k J h β ν ↔ β ∈ Set.Ico 0 (Real.artanh newArg/(2*J+|h|)) := line_interval k hk J h β ν hj hb
example (k : ℕ) (hk : k ≤ 3) (J h ν : ℝ) (hj : 0 < J) (hn : 0 ≤ ν) :
    ∃ β : ℝ, 0 < β ∧ ¬coverCriterion 1 k J h β 0 ν ∧ lineTest k J h β ν ∧
      CoverMixing 1 k J h β 0 ν := strict_witness k hk J h ν hj hn
example :
    (10.444907:ℝ) < newArg / oldArg ∧ newArg / oldArg < 10.444908 := tanh_gain 
example (J h : ℝ) (hj : 0 < J) :
    let r := (artanh newArg/(2*J+|h|))/(artanh oldArg/(2*J+|h|))
    (10.444993:ℝ) < r ∧ r < 10.444995 := beta_gain J h hj
end
section
open IsingStability.Stopped.Cover.Last Real
example (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J)
    (hb : 0 ≤ β) (hn : 0 ≤ ν) (hx : β*(2*J+|h|) < Real.artanh ((72*coverOptTime 1)⁻¹)) :
    CoverMixing 1 k J h β 0 ν := line_mix k hk J h β ν hj hb hn hx
example (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J)
    (hb : 0 ≤ β) (hn : 0 ≤ ν) (he : β*(2*J+|h|) = Real.artanh Cover.newArg) :
    ¬Cover.lineTest k J h β ν ∧ CoverMixing 1 k J h β 0 ν := previous_boundary k hk J h β ν hj hb hn he
example (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : β*(2*J+|h|) = artanh arg) :
    load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) = 1/2 := line_boundary k hk J h β ν he
example :
    (11.75052:ℝ) < arg / Cover.oldArg ∧ arg / Cover.oldArg < 11.75053 := tanh_gain 
example (J h : ℝ) (hj : 0 < J) :
    let r := (artanh arg/(2*J+|h|))/(artanh Cover.oldArg/(2*J+|h|))
    (11.75064:ℝ) < r ∧ r < 11.75065 := beta_gain J h hj
example : arg / Cover.newArg = 9/8 := gain
example : cost 1 = 1 := by norm_num [cost]
example : cost 3 = 4 := by norm_num [cost]
example {a r : ℕ} {T S : ℝ} (hr : 0 < r) (he : Cover.load a r T S = 1/2) :
    1/2 + load a r T S = 1 - 1/(6*(r:ℝ)) ∧ load a r T S < 1/2 := endpoint hr he
end

