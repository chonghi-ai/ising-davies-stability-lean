import Block32Main

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Cover.load
#print IsingStability.Stopped.Cover.Near
#print IsingStability.Stopped.Cover.Close
#print IsingStability.Stopped.ClockGrid.Schedule.Origin.Realizes
#print IsingStability.Stopped.MRSCTInput
#check IsingStability.Stopped.Cover.op_test
#check IsingStability.Stopped.Cover.dual_bounded
#check IsingStability.Stopped.Cover.trace_bdd
#check IsingStability.Stopped.Cover.dual_size
#check IsingStability.Stopped.Cover.dual_diff
#check IsingStability.Stopped.Cover.patch_comm
#check IsingStability.Stopped.Cover.patch_out
#check IsingStability.Stopped.Cover.kernel
#check IsingStability.Stopped.Cover.commute_local
#check IsingStability.Stopped.Cover.load_sum
#check IsingStability.Stopped.Cover.joint_load
#check IsingStability.Stopped.Cover.mix_add
#check IsingStability.Stopped.Cover.disjoint_terms
#check IsingStability.Stopped.Cover.local_gkls
#check IsingStability.Stopped.Cover.mix_site
#check IsingStability.Stopped.Cover.mix_extra
#check IsingStability.Stopped.Cover.split
#check IsingStability.Stopped.Cover.difference
#check IsingStability.Stopped.Cover.subfamily
#check IsingStability.Stopped.Cover.comparison_with
#check IsingStability.Stopped.Cover.comparison
#check IsingStability.Stopped.Cover.dual_limit
#check IsingStability.Stopped.Cover.limit_pair
#check IsingStability.Stopped.Cover.limit_bound
#check IsingStability.Stopped.Cover.limit_absorb
#check IsingStability.Stopped.Cover.limit_idem
#check IsingStability.Stopped.Cover.limit_kernel
#check IsingStability.Stopped.Cover.limit_exact
#check IsingStability.Stopped.Cover.op_comm
#check IsingStability.Stopped.Cover.scalar_comm
#check IsingStability.Stopped.Cover.commuting
#check IsingStability.Stopped.Cover.composed
#check IsingStability.Stopped.Cover.dual_commute
#check IsingStability.Stopped.Cover.dual_compose
#check IsingStability.Stopped.Cover.limit_commute
#check IsingStability.Stopped.Cover.half_bound
#check IsingStability.Stopped.Cover.step_near
#check IsingStability.Stopped.Cover.ready_near
#check IsingStability.Stopped.Cover.ready
#check IsingStability.Stopped.Cover.twirl_residual
#check IsingStability.Stopped.Cover.twirl_fixed
#check IsingStability.Stopped.Cover.twirl_close
#check IsingStability.Stopped.Cover.twirl_preserves
#check IsingStability.Stopped.Cover.sweep
#check IsingStability.Stopped.Cover.average
#check IsingStability.Stopped.Cover.scalar
#check IsingStability.Stopped.Cover.supported
#check IsingStability.Stopped.Cover.flow_apply
#check IsingStability.Stopped.Cover.integral_bound
#check IsingStability.Stopped.Cover.dual_minus
#check IsingStability.Stopped.Cover.duhamel
#check IsingStability.Stopped.Cover.window
#check IsingStability.Stopped.Cover.floor_rate
#check IsingStability.Stopped.Cover.initial
#check IsingStability.Stopped.Cover.uniform_close
#check IsingStability.Stopped.Cover.difference_bound
#check IsingStability.Stopped.Cover.extra_bound
#check IsingStability.Stopped.Cover.reference_gkls
#check IsingStability.Stopped.Cover.projections
#check IsingStability.Stopped.Cover.one_step
#check IsingStability.Stopped.Cover.tail
#check IsingStability.Stopped.Cover.pair_bound
#check IsingStability.Stopped.Cover.mixing
#check IsingStability.Stopped.Cover.margin
#check IsingStability.Stopped.Cover.original_margin
#check IsingStability.Stopped.Cover.improved
#check IsingStability.Stopped.Cover.mrsct
#check IsingStability.Stopped.Cover.appendix
#check IsingStability.Stopped.Cover.sharp
#check IsingStability.Stopped.Cover.four
#check IsingStability.Stopped.Cover.near_zero_margin
#check IsingStability.Stopped.Cover.near_volterra
#check IsingStability.Stopped.Cover.statewise_zero
#check IsingStability.Stopped.Cover.finite_zero
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.physical
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.identify
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.unique
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.profile_realized
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.profile_iff
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.lemma61
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.realized_iff_limit
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.extra
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.cor62
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.side_of
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.both
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.spliced
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.forced
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.correction
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.ordered_gap
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.marginal_criterion
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.mark_law
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.side_law
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.origin_order
#check IsingStability.Stopped.ClockGrid.Schedule.Origin.separate

section
open IsingStability.Stopped.Cover
example : MRSCTInput := mrsct
variable (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
include hj hb he hn
example (hc : coverCriterion d k J h β ε ν) : CoverMixing d k J h β ε ν :=
  appendix d k J h β ε ν hj hb he hn hc
example (hc : 4*coverOptTime d*(↑(2*d+1):ℝ)*↑(max (2*d+1) k)*coverBudget d J h β ε ν < 1/2) :
    CoverMixing d k J h β ε ν :=
  four d k J h β ε ν hj hb he hn hc
example (hc : 3/2*coverOptTime d*(↑(2*d+1):ℝ)*↑(max (2*d+1) k)*coverBudget d J h β ε ν < 1/2) :
    CoverMixing d k J h β ε ν :=
  sharp d k J h β ε ν hj hb he hn hc
end


section
open IsingStability.Stopped.Cover
open scoped Matrix.Norms.L2Operator
variable {U : Type} [Fintype U] [DecidableEq U] {D K Q : EndBlock U}
    (hd : IsGKLS D) (hk : IsGKLS K) (hc : Commute D K)
    (hl : ∀ M, Tendsto (fun t => EntryFlow.flow D t M) atTop (𝓝 (Q M)))
    {T : ℝ} (ht : 0 ≤ T) (hh : ∀ x ∈ diamondBall (flowLinear D T - Q), x ≤ 1/2)

example (A : Block U) (C : ℝ) (hn : 0 ≤ C)
    (h : ∀ M : Block U, traceNorm M ≤ 1 → ‖matrixTrace U (M * A)‖ ≤ C) :
    ‖A‖ ≤ C := Cover.op_test A C hn h
example (f : Block U) : ‖observableDual D f‖ ≤ traceSize D * ‖f‖ :=
  dual_size (observableDual_trace D hd) f
example (f : Block U) : ‖observableDual K f - observableDual D f‖ ≤ traceSize (K - D) * ‖f‖ :=
  dual_diff hd hk f
example (f : Block U) : Tendsto (fun t => flowDual D t f) atTop (𝓝 (observableDual Q f)) :=
  dual_limit hl f
example (M f : Block U) : matrixTrace U (Q M * f) = matrixTrace U (M * observableDual Q f) :=
  limit_pair hl hd M f
example (f : Block U) : ‖observableDual Q f‖ ≤ ‖f‖ :=
  limit_bound hl hd f
example (s : ℝ) (f : Block U) : flowDual D s (observableDual Q f) = observableDual Q f :=
  (limit_absorb hl hd s f).1
example (f : Block U) : observableDual Q (observableDual Q f) = observableDual Q f :=
  limit_idem hl hd f
example (f : Block U) : observableDual D (observableDual Q f) = 0 :=
  limit_kernel hl hd f
example (f : Block U) : observableDual Q f = f ↔ observableDual D f = 0 :=
  limit_exact hl hd f
example (s t : ℝ) (M : Block U) :
    EntryFlow.flow D s (EntryFlow.flow K t M) = EntryFlow.flow K t (EntryFlow.flow D s M) :=
  Cover.commuting hc s t M
example (s : ℝ) (M : Block U) : EntryFlow.flow (D+K) s M = EntryFlow.flow D s (EntryFlow.flow K s M) :=
  Cover.composed hc s M
example (s t : ℝ) (f : Block U) : flowDual D s (flowDual K t f) = flowDual K t (flowDual D s f) :=
  dual_commute hd hk hc s t f
example (s : ℝ) (f : Block U) : flowDual (D+K) s f = flowDual K s (flowDual D s f) :=
  dual_compose hd hk hc s f
example (s : ℝ) (f : Block U) : observableDual Q (flowDual K s f) = flowDual K s (observableDual Q f) :=
  limit_commute hd hl hk hc s f
example (f : Block U) : ‖flowDual D T f - observableDual Q f‖ ≤ 1/2 * ‖f‖ :=
  half_bound hd hl hh f
example (f g : Block U) (hg : observableDual Q g = g) :
    ‖flowDual (D+K) T f - observableDual Q (flowDual (D+K) T f)‖ ≤ 1/2 * ‖f-g‖ :=
  step_near hd hl ht hh hk hc f g hg
end

section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V] {i : V}
    {D Q : EndBlock (Spin V)} {T : ℝ}
    (hd : IsGKLS D) (ht : 0 ≤ T)
    (hb : ∀ M, observableDual D M = 0 → ∀ z, spinAd i z M = M)
    (hl : ∀ M, Tendsto (fun t => EntryFlow.flow D t M) atTop (𝓝 (Q M)))
    (hh : ∀ x ∈ diamondBall (flowLinear D T - Q), x ≤ 1/2)

example (f : Block (Spin V)) (z : Bool) : spinAd i z (observableDual Q f) = observableDual Q f :=
  (Cover.ready hd ht hb hl hh).2.1 f z
example (K : EndBlock (Spin V)) (hk : IsGKLS K) (hc : Commute D K)
    (f g : Block (Spin V)) (hg : observableDual Q g = g) :
    ‖flowDual (D+K) T f - observableDual Q (flowDual (D+K) T f)‖ ≤ 1/2 * ‖f-g‖ :=
  (Cover.ready_near hd ht hb hl hh).2.2 K hk hc f g hg
end

section
open IsingStability.Stopped.Cover
example {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (n : ℕ) :
    3/2 * (n:ℝ) * (3/4:ℝ)^⌊t/T⌋₊ ≤
      4 * volterraFactor T 0 * n * Real.exp (-volterraRate T 0 * t) :=
  near_volterra hT ht n
example : MRSCTFinite := finite_zero
example : MRSCTInput := MRSCTFinite.uniform finite_zero
end


section
open IsingStability.Stopped.Cover
open scoped Matrix.Norms.L2Operator Classical
variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [Fintype A]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}
    (hc : LocalCover R P D E F a r T B S) (har : a ≤ r) (hs : 0 ≤ S)
    (i : V) (l : A) (M : Block (Spin V)) (u : ℝ) (hu : 0 ≤ u)

example : IsGKLS ((∑ i, E i) + ∑ j, F j) := hc.target_gkls
example : IsGKLS (D i) := Cover.local_gkls (hc.refSite i)
example : IsGKLS (E i) := Cover.local_gkls (hc.newSite i)
example : IsGKLS (F l) := Cover.local_gkls (hc.extra l)
example : Cover.touches (R i) (R i) := ⟨i,hc.covers i,hc.covers i⟩
example (h : ¬ Cover.touches (R i) (P l)) : Commute (D i) (F l) :=
  Cover.disjoint_terms h (hc.refSite i) (hc.extra l)
example (j : V) (h : ¬ Cover.touches (R i) (R j)) : Commute (D i) (E j) :=
  Cover.disjoint_terms h (hc.refSite i) (hc.newSite j)
example (j : V) : IsGKLS (mixed (R i) R D E j) ∧ Commute (D i) (mixed (R i) R D E j) :=
  Cover.mix_site hc i j
example : IsGKLS (mixed (R i) P 0 F l) ∧ Commute (D i) (mixed (R i) P 0 F l) :=
  Cover.mix_extra hc i l
example : (∑ j, if touches (R i) (R j) then traceSize (E j - D j) else 0) +
    (∑ j, if touches (R i) (P j) then traceSize (F j) else 0) ≤ (a : ℝ)*S :=
  Cover.joint_load hc hs i
example : ∃ K, IsGKLS K ∧ Commute (D i) K ∧
    D i + K = (∑ j, mixed (R i) R D E j) + ∑ j, mixed (R i) P 0 F j :=
  Cover.split hc i
example : ((∑ j, E j) + ∑ j, F j) - ((∑ j, mixed (R i) R D E j) + ∑ j, mixed (R i) P 0 F j) =
      (∑ j, if touches (R i) (R j) then E j - D j else 0) +
        ∑ j, if touches (R i) (P j) then F j else 0 := Cover.difference i
example :
    ∃ K, IsGKLS K ∧ Commute (D i) K ∧ ∀ (M : Block (Spin V)) (u : ℝ), 0 ≤ u →
      (∀ j, ‖observableDual (E j - D j) M‖ ≤ 2 * (r:ℝ) * traceSize (E j - D j) * u) →
      (∀ j, ‖observableDual (F j) M‖ ≤ 2 * (r:ℝ) * traceSize (F j) * u) →
      ‖observableDual (((∑ j, E j) + ∑ j, F j) - (D i + K)) M‖ ≤ 2 * (a:ℝ) * r * S * u :=
  Cover.comparison hc har hs i
example :
    ∃ K, IsGKLS K ∧ Commute (D i) K ∧ ∀ (M : Block (Spin V)) (u : ℝ), 0 ≤ u →
      (∀ j, ‖observableDual (E j - D j) M‖ ≤ (3/2) * (r:ℝ) * traceSize (E j - D j) * u) →
      (∀ j, ‖observableDual (F j) M‖ ≤ (3/2) * (r:ℝ) * traceSize (F j) * u) →
      ‖observableDual (((∑ j, E j) + ∑ j, F j) - (D i + K)) M‖ ≤ (3/2) * (a:ℝ) * r * S * u :=
  Cover.comparison_with hc har hs (by norm_num : (0:ℝ) ≤ 3/2) i
end


section
open IsingStability.Stopped.ClockGrid IsingStability.Stopped.ClockGrid.Schedule
open IsingStability.Stopped.ClockGrid.Schedule.Origin
open IsingStability.Stopped.ClockPast IsingStability.Stopped.UniformMark
open MeasureTheory
variable {d : ℕ} {J h β κ : ℝ}
  (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
  {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {M : Ω → Measure (Point d)} {N : Ω' → Measure (Point d)}
  {X : Ω → Spins d} {Y : Ω' → Spins d}
  (hp : PoissonInput μ M) (hq : PoissonInput ν N)
  (hx : ∀ᵐ w ∂μ, Harris J h β (M w) (X w))
  (hy : ∀ᵐ w ∂ν, Harris J h β (N w) (Y w))
  (S : Schedule d J h β) (t : Span)

example : ∃! g, Realizes d J h β g := Origin.unique hd hJ hb h
example : Realizes d J h β S.latticeGap := physical S hd hJ hb
example : Realizes d J h β (profile hd hJ hb h) := profile_realized hd hJ hb h
example (g : Span → ℝ) : Realizes d J h β g ↔ g = profile hd hJ hb h :=
  profile_iff hd hJ hb h g
example (g : Span → ℝ) :
    Realizes d J h β g ↔ ∀ x, Tendsto (sideGap d J h β x.val) atTop (𝓝 (g x)) :=
  realized_iff_limit hd hJ hb h g
example : profile hd hJ hb h t = uInfinity d J h β t.val :=
  (Origin.lemma61 hd hJ hb h t 1 le_rfl 5 le_rfl).1
example (R : ℕ) (hr : 1 ≤ R) :
    |uTorus d (2*R+3) (by omega) J h β t.val - profile hd hJ hb h t| ≤ speedTheta d R t.val :=
  (Origin.lemma61 hd hJ hb h t R hr _ le_rfl).2.1
example : Tendsto (sideGap d J h β t.val) atTop (𝓝 (profile hd hJ hb h t)) :=
  (Origin.lemma61 hd hJ hb h t 1 le_rfl 5 le_rfl).2.2
example (R L : ℕ) (hl : 2*R+3 ≤ L) :
    |uTorus d L (by omega) J h β t.val - profile hd hJ hb h t| ≤
      (2*(d:ℝ))^R * t.val^(R+1) / ((R+1).factorial:ℝ) := Origin.extra hd hJ hb h t R L hl
example : GapRelaxation (atTime hd hJ hb h) ↔ StableForAllBudgets d J h β κ :=
  (Origin.cor62 hd hJ hb h κ hk).1
example : GapRelaxation (atTime hd hJ hb h) ↔ FixedRangeMixing d J h β κ :=
  (Origin.cor62 hd hJ hb h κ hk).2
example : ∀ᵐ w ∂μ, ∀ x, X w x false ≤ X w x true :=
  origin_order hd hJ hb hp hx
example (c : Bool) : ∀ᵐ w ∂μ, ∀ x, X w x c = S.spins hd hJ hb (M w) x c :=
  forced hd hJ hb hp (hx.mono fun _ hz => side_of hz c) S
example (c : Bool) : plusAt μ X t c = plusAt ν Y t c :=
  (side_law hd hJ hb hp hq c (hx.mono fun _ hz => side_of hz c)
    (hy.mono fun _ hz => side_of hz c) t).2.2
example (hm : ∀ c, NullMeasurableSet {w | X w t c 0 = true} μ) :
    gapAt μ X t = plusAt μ X t true - plusAt μ X t false + 2 * μ.real (reversal X t) :=
  Origin.correction t hm
example (P : Bool → Ω → Measure (Point d)) (hp' : ∀ c, PoissonInput μ (P c))
    (hx' : ∀ c, ∀ᵐ w ∂μ, Side J h β (P c w) (X w) c) :
    gapAt μ X t = profile hd hJ hb h t ↔ ∀ᵐ w ∂μ, X w t false 0 ≤ X w t true 0 :=
  Origin.separate hd hJ hb P hp' hx' t
end

