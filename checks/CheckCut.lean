import Cut27Defs
import Cut27Expand
import Cut27Ratio
import Ghost27Defs
import Ghost27Directed
import Ghost27Half
import Ghost27Free
import Plus27Site
import Plus27Translate
import Plus27Compare
import Plus27Weights
import Plus27Energy
import Plus27Mono
import Switch27Flip
import Switch27Parity
import Switch27Walk
import Switch27Exit
import Switch27Map
import Cut27Odd
import Ghost27Entries
import Ghost27Full
import Ghost27Hamiltonian
import Ghost27Gauge
import Ghost27Site
import Plus27Right
import Plus27Inf
import Switch27Count
import Switch27Sum
import Cut27Graph
import Cut27Face
import Cut27Slot
import Cut27Count
import Cut27Term
import Ghost27Faces
import Plus27Region
import Plus27Flux
import Plus27Charged
import Plus27Periodic
import Switch27Multi
import Cut27Box
import Cut27Necessity
import Plus27Full
import Plus27Time
import Cut27Rates
import Cut27Exact
import Cut27Linear
import Cut27Test
import Cut27Torus

open IsingStability.Stopped Filter Topology
set_option autoImplicit false
#print IsingStability.Stopped.Susc.Free.SL.char
#print IsingStability.Stopped.Susc.Free.SL.Sources
#print IsingStability.Stopped.Susc.Free.SL.sector
#print IsingStability.Stopped.Susc.Free.SL.Z
#print IsingStability.Stopped.Susc.Free.SL.logWt
#print IsingStability.Stopped.Susc.Free.SL.corr
#print IsingStability.Stopped.Susc.Free.SL.incidences
#print IsingStability.Stopped.Susc.Free.SL.Walk
#print IsingStability.Stopped.Susc.Free.SL.route
#print IsingStability.Stopped.Susc.Free.SL.singles
#print IsingStability.Stopped.Susc.Free.SL.H
#print IsingStability.Stopped.Susc.Free.SL.E
#print IsingStability.Stopped.Susc.Free.SL.faces
#print IsingStability.Stopped.Susc.Free.SL.faceSum
#print IsingStability.Stopped.Susc.Free.SL.cross
#print IsingStability.Stopped.Susc.Free.SL.test
#print IsingStability.Stopped.Susc.Free.SL.sitePlus
#print IsingStability.Stopped.Susc.Free.SL.orderedSet
#print IsingStability.Stopped.Susc.Free.SL.criticalBeta
#print IsingStability.Stopped.Susc.Free.SL.Charged
#print IsingStability.Stopped.Susc.Free.SL.Wcrit
#print IsingStability.Stopped.Susc.Free.SL.timeFactor
#print IsingStability.Stopped.Susc.Free.SL.ExtendedTorus
#print IsingStability.Stopped.Susc.Free.Cut
#check IsingStability.Stopped.Susc.Free.SL.char_empty
#check IsingStability.Stopped.Susc.Free.SL.tanh_bounds
#check IsingStability.Stopped.Susc.Free.SL.exp_edge
#check IsingStability.Stopped.Susc.Free.SL.weight_expand
#check IsingStability.Stopped.Susc.Free.SL.sign_char
#check IsingStability.Stopped.Susc.Free.SL.orthogonal
#check IsingStability.Stopped.Susc.Free.SL.numerator
#check IsingStability.Stopped.Susc.Free.SL.partition
#check IsingStability.Stopped.Susc.Free.SL.Z_pos
#check IsingStability.Stopped.Susc.Free.SL.high_temperature
#check IsingStability.Stopped.Susc.Free.SL.H_mem
#check IsingStability.Stopped.Susc.Free.SL.E_mem
#check IsingStability.Stopped.Susc.Free.SL.embed_val
#check IsingStability.Stopped.Susc.Free.SL.embed_zero
#check IsingStability.Stopped.Susc.Free.SL.directed_mem
#check IsingStability.Stopped.Susc.Free.SL.cube_sub
#check IsingStability.Stopped.Susc.Free.SL.step_unique
#check IsingStability.Stopped.Susc.Free.SL.undo_step
#check IsingStability.Stopped.Susc.Free.SL.revLabel_value
#check IsingStability.Stopped.Susc.Free.SL.revLabel_invol
#check IsingStability.Stopped.Susc.Free.SL.revLabel_sign
#check IsingStability.Stopped.Susc.Free.SL.E_directed
#check IsingStability.Stopped.Susc.Free.SL.half_directed
#check IsingStability.Stopped.Susc.Free.SL.incl_inj
#check IsingStability.Stopped.Susc.Free.SL.directed_field
#check IsingStability.Stopped.Susc.Free.SL.ghost_free
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_centre
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_eq
#check IsingStability.Stopped.Susc.Free.SL.translateBox_val
#check IsingStability.Stopped.Susc.Free.SL.translateBox_centre
#check IsingStability.Stopped.Susc.Free.SL.translateBox_update
#check IsingStability.Stopped.Susc.Free.SL.translateBox_entry
#check IsingStability.Stopped.Susc.Free.SL.translateBox_prob
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_compare
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_le
#check IsingStability.Stopped.Susc.Free.SL.exponent_twin
#check IsingStability.Stopped.Susc.Free.SL.exponent_pos
#check IsingStability.Stopped.Susc.Free.SL.exponent_increase
#check IsingStability.Stopped.Susc.Free.SL.exponent_mono
#check IsingStability.Stopped.Susc.Free.SL.stubWeight_nonneg
#check IsingStability.Stopped.Susc.Free.SL.stubObs_sign
#check IsingStability.Stopped.Susc.Free.SL.stub_energy
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_mean
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_nonneg
#check IsingStability.Stopped.Susc.Free.SL.sitePlus_mono
#check IsingStability.Stopped.Susc.Free.SL.boxPlus_nonneg
#check IsingStability.Stopped.Susc.Free.SL.boxPlus_mono
#check IsingStability.Stopped.Susc.Free.SL.slabMStar_nonneg
#check IsingStability.Stopped.Susc.Free.SL.slabMStar_mono
#check IsingStability.Stopped.Susc.Free.SL.singles_change
#check IsingStability.Stopped.Susc.Free.SL.change_size
#check IsingStability.Stopped.Susc.Free.SL.change_restore
#check IsingStability.Stopped.Susc.Free.SL.change_weight
#check IsingStability.Stopped.Susc.Free.SL.edge_square
#check IsingStability.Stopped.Susc.Free.SL.mark_one
#check IsingStability.Stopped.Susc.Free.SL.char_toggle
#check IsingStability.Stopped.Susc.Free.SL.char_append
#check IsingStability.Stopped.Susc.Free.SL.char_reverse
#check IsingStability.Stopped.Susc.Free.SL.char_single
#check IsingStability.Stopped.Susc.Free.SL.char_change
#check IsingStability.Stopped.Susc.Free.SL.char_change_other
#check IsingStability.Stopped.Susc.Free.SL.walk_sites
#check IsingStability.Stopped.Susc.Free.SL.walk_parity
#check IsingStability.Stopped.Susc.Free.SL.walk_prefix
#check IsingStability.Stopped.Susc.Free.SL.joined_step
#check IsingStability.Stopped.Susc.Free.SL.joined_edge
#check IsingStability.Stopped.Susc.Free.SL.joined_inside
#check IsingStability.Stopped.Susc.Free.SL.exit_exists
#check IsingStability.Stopped.Susc.Free.SL.route_spec
#check IsingStability.Stopped.Susc.Free.SL.exit_route
#check IsingStability.Stopped.Susc.Free.SL.switch_recover
#check IsingStability.Stopped.Susc.Free.SL.switch_weight
#check IsingStability.Stopped.Susc.Free.SL.switch_mem
#check IsingStability.Stopped.Susc.Free.SL.pair_pow
#check IsingStability.Stopped.Susc.Free.SL.degree_flip
#check IsingStability.Stopped.Susc.Free.SL.pair_prod
#check IsingStability.Stopped.Susc.Free.SL.degree_prod
#check IsingStability.Stopped.Susc.Free.SL.sources_iff
#check IsingStability.Stopped.Susc.Free.SL.step_tests
#check IsingStability.Stopped.Susc.Free.SL.step_embed
#check IsingStability.Stopped.Susc.Free.SL.rooted_entry
#check IsingStability.Stopped.Susc.Free.SL.full_double
#check IsingStability.Stopped.Susc.Free.SL.boundary_entry
#check IsingStability.Stopped.Susc.Free.SL.rooted_log
#check IsingStability.Stopped.Susc.Free.SL.gauge_sign
#check IsingStability.Stopped.Susc.Free.SL.gauge_log
#check IsingStability.Stopped.Susc.Free.SL.gauge_obs
#check IsingStability.Stopped.Susc.Free.SL.ghost_site
#check IsingStability.Stopped.Susc.Free.SL.ghost_centre
#check IsingStability.Stopped.Susc.Free.SL.beta_nonneg
#check IsingStability.Stopped.Susc.Free.SL.glb_sInf
#check IsingStability.Stopped.Susc.Free.SL.order_above
#check IsingStability.Stopped.Susc.Free.SL.order_below
#check IsingStability.Stopped.Susc.Free.SL.order_right
#check IsingStability.Stopped.Susc.Free.SL.order_frequent
#check IsingStability.Stopped.Susc.Free.SL.glb_critical
#check IsingStability.Stopped.Susc.Free.SL.criticalBeta_top
#check IsingStability.Stopped.Susc.Free.SL.criticalBeta_glb
#check IsingStability.Stopped.Susc.Free.SL.glb_eq
#check IsingStability.Stopped.Susc.Free.SL.finite_critical
#check IsingStability.Stopped.Susc.Free.SL.excluded_glb
#check IsingStability.Stopped.Susc.Free.SL.excluded_static
#check IsingStability.Stopped.Susc.Free.SL.sum_labelled
#check IsingStability.Stopped.Susc.Free.SL.switch_le
#check IsingStability.Stopped.Susc.Free.SL.simon_lieb
#check IsingStability.Stopped.Susc.Free.SL.move_cube
#check IsingStability.Stopped.Susc.Free.SL.move_out
#check IsingStability.Stopped.Susc.Free.SL.in_target
#check IsingStability.Stopped.Susc.Free.SL.orient
#check IsingStability.Stopped.Susc.Free.SL.inside_internal
#check IsingStability.Stopped.Susc.Free.SL.touches
#check IsingStability.Stopped.Susc.Free.SL.cross_step
#check IsingStability.Stopped.Susc.Free.SL.cross_info
#check IsingStability.Stopped.Susc.Free.SL.slot_injective
#check IsingStability.Stopped.Susc.Free.SL.face_count
#check IsingStability.Stopped.Susc.Free.SL.face_bound
#check IsingStability.Stopped.Susc.Free.SL.cross_vertices
#check IsingStability.Stopped.Susc.Free.SL.zero_in
#check IsingStability.Stopped.Susc.Free.SL.plus_out
#check IsingStability.Stopped.Susc.Free.SL.one_term
#check IsingStability.Stopped.Susc.Free.SL.cut_cross
#check IsingStability.Stopped.Susc.Free.SL.ghost_directions
#check IsingStability.Stopped.Susc.Free.SL.ghost_faces
#check IsingStability.Stopped.Susc.Free.SL.singleton_multiplicity
#check IsingStability.Stopped.Susc.Free.SL.facet_size
#check IsingStability.Stopped.Susc.Free.SL.ghost_degree
#check IsingStability.Stopped.Susc.Free.SL.polylog_below
#check IsingStability.Stopped.Susc.Free.SL.cut_region
#check IsingStability.Stopped.Susc.Free.SL.finite_region
#check IsingStability.Stopped.Susc.Free.SL.cut_torus
#check IsingStability.Stopped.Susc.Free.SL.criticalBeta_pos
#check IsingStability.Stopped.Susc.Free.SL.criticalBeta_chain
#check IsingStability.Stopped.Susc.Free.SL.charged_pos
#check IsingStability.Stopped.Susc.Free.SL.zero_corr
#check IsingStability.Stopped.Susc.Free.SL.shell_mass
#check IsingStability.Stopped.Susc.Free.SL.charged_above
#check IsingStability.Stopped.Susc.Free.SL.charged_glb
#check IsingStability.Stopped.Susc.Free.SL.glb_flux
#check IsingStability.Stopped.Susc.Free.SL.charged_row
#check IsingStability.Stopped.Susc.Free.SL.charged_chi
#check IsingStability.Stopped.Susc.Free.SL.switch_powers
#check IsingStability.Stopped.Susc.Free.SL.switch_functional
#check IsingStability.Stopped.Susc.Free.SL.switch_coefficient
#check IsingStability.Stopped.Susc.Free.SL.cut_faces
#check IsingStability.Stopped.Susc.Free.SL.cut_strong
#check IsingStability.Stopped.Susc.Free.SL.cut
#check IsingStability.Stopped.Susc.Free.SL.critical_nonsummable
#check IsingStability.Stopped.Susc.Free.SL.static
#check IsingStability.Stopped.Susc.Free.SL.below_of_summable
#check IsingStability.Stopped.Susc.Free.SL.critical_pos
#check IsingStability.Stopped.Susc.Free.SL.critical_chain
#check IsingStability.Stopped.Susc.Free.SL.necessary
#check IsingStability.Stopped.Susc.Free.SL.necessary_stable
#check IsingStability.Stopped.Susc.Free.SL.necessary_finite
#check IsingStability.Stopped.Susc.Free.SL.cut_extended
#check IsingStability.Stopped.Susc.Free.SL.timeFactor_pos
#check IsingStability.Stopped.Susc.Free.SL.charged_gap
#check IsingStability.Stopped.Susc.Free.SL.charged_distance
#check IsingStability.Stopped.Susc.Free.SL.charged_mixing
#check IsingStability.Stopped.Susc.Free.SL.charged_time
#check IsingStability.Stopped.Susc.Free.SL.strong_charged
#check IsingStability.Stopped.Susc.Free.SL.strong_actual
#check IsingStability.Stopped.Susc.Free.SL.Wcrit_bounds
#check IsingStability.Stopped.Susc.Free.SL.spectral
#check IsingStability.Stopped.Susc.Free.SL.slow
#check IsingStability.Stopped.Susc.Free.SL.slow_error
#check IsingStability.Stopped.Susc.Free.SL.face_covered
#check IsingStability.Stopped.Susc.Free.SL.face_exact
#check IsingStability.Stopped.Susc.Free.SL.susceptibility
#check IsingStability.Stopped.Susc.Free.SL.timed
#check IsingStability.Stopped.Susc.Free.SL.factor_linear
#check IsingStability.Stopped.Susc.Free.SL.slow_linear
#check IsingStability.Stopped.Susc.Free.SL.test_continuous
#check IsingStability.Stopped.Susc.Free.SL.test_nonneg
#check IsingStability.Stopped.Susc.Free.SL.iterate
#check IsingStability.Stopped.Susc.Free.SL.test_ordered
#check IsingStability.Stopped.Susc.Free.SL.test_excluded
#check IsingStability.Stopped.Susc.Free.SL.test_below
#check IsingStability.Stopped.Susc.Free.SL.necessary_classical
#check IsingStability.Stopped.Susc.Free.SL.torus
#check IsingStability.Stopped.Susc.Free.SL.torus_finite
#check IsingStability.Stopped.Susc.Free.SL.necessary_transverse

section
open IsingStability.Stopped.Susc.Free.SL
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    {p q : L → V} {A B T : Finset L} {a b : V} {S : V → Prop} {K : ℝ}
example (x : Spin V) : char p q ∅ x = 1 := char_empty p q x
example : Sources p q A a b ↔ ∀ i, incidences p q A i % 2 = hits a b i % 2 :=
  sources_iff p q A a b
example (hK : 0 ≤ K) : 0 ≤ Real.tanh K ∧ Real.tanh K ≤ K := tanh_bounds hK
example (x : Spin V) : Real.exp (logWt p q K A x) = Real.cosh K ^ A.card *
    ∑ B ∈ A.powerset, Real.tanh K ^ B.card * char p q B x := weight_expand p q K A x
example : 0 < Z p q (Real.tanh K) A a a := Z_pos p q K A a
example : corr p q K A a b = Z p q (Real.tanh K) A a b / Z p q (Real.tanh K) A a a :=
  high_temperature p q K A a b a
example (hK : 0 ≤ K) (ha : S a) (hb : ¬ S b) (he : B ⊆ A)
    (hi : ∀ e ∈ B, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ A, e ∉ B → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    corr p q K A a b ≤ ∑ e ∈ T, Real.tanh K * corr p q K B a (p e) * corr p q K A (q e) b :=
  simon_lieb hK ha hb he hi hx
end

section
open IsingStability.Stopped.Susc.Free IsingStability.Stopped.Susc.Free.SL
variable {d L N n r : ℕ} {J h β βc κ δ : ℝ} (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hk : 0 ≤ κ) (hd : 0 < d) (he : criticalBeta d J ≤ ENNReal.ofReal β) (hl : 3 ≤ L)
example (hr : r+2 ≤ N) : Set.InjOn (slot (d := d) (N := N) (r+1)) ↑(cross d N (r+1)) :=
  slot_injective d hr
example (hr : r+2 ≤ N) (f : PhaseSite d → ℝ) :
    ∑ e ∈ cross d N (r+1), f (slot (r+1) e).1 = faceSum d r f := face_exact hr f
example (hn : n+(r+2) ≤ N) : boxPlus d J β N ≤ test d r (β*J) * boxPlus d J β n :=
  cut_faces hJ hb hn d
example : boxPlus d J β (n+(r+2)) ≤ ((d:ℝ) * Real.tanh (β*J) *
    ∑ z ∈ shell d r, finiteCorr (β*J) (cube d (r+1)) 0 z) * boxPlus d J β n :=
  cut_strong hJ hb d r n
example : Cut d J β := cut hJ hb
example (k : ℕ) : boxPlus d J β (n+k*(r+2)) ≤ test d r (β*J)^k * boxPlus d J β n :=
  SL.iterate hJ hb d r k n
example (ht : test d r (β*J) < 1) : ENNReal.ofReal β < criticalBeta d J := test_below hJ hb ht
example (hc : IsGLB (orderedSet d J) βc) : ¬Summable (G (d := d) (βc*J)) :=
  critical_nonsummable hJ hc
example : Susc.StaticInput d J β := SL.static hJ hb he
example : 0 < criticalBeta d J := critical_pos hd hJ
example : criticalBeta 1 J = ⊤ := critical_chain hJ
example (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 := necessary hd hJ hb hk hp
example (hs : StableForAllBudgets d J h β κ) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 := necessary_stable hd hJ hb hk hs
example (h₁ : GapRelaxation (uInfinity d J h β)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 := necessary_classical hd hJ hb h₁
example : timeFactor L (Wcrit d J) ≤ Susc.chi d L J β := susceptibility hJ hb he hl
example : mswSpectralGap d L (β*J) ≤ (timeFactor L (Wcrit d J))⁻¹ := SL.spectral hJ hb he hl
example {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / timeFactor L (Wcrit d J)) ≤ gibbsDistance d L J 0 β κ t :=
  timed hJ hb hk he hl ht
example (hδ : 0 < δ) : Real.log (1/δ) * timeFactor L (Wcrit d J) ≤
    mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ := slow_error hJ hb hk he hl hδ
example : mswSpectralGap d L (β*J) < (2*(d:ℝ))/L ∧
    Real.log 2 * ((L:ℝ)/(2*d)) < gibbsHalfTime d J 0 β κ L := slow_linear hd hJ hb hk he hl
end


section
open IsingStability.Stopped.Susc.Free IsingStability.Stopped.Susc.Free.SL
variable {d N r : ℕ} (K J β : ℝ) (i j : ↥(cube d N)) (e : Label d N)
    (x : Spin (Vertex d N)) (y : Spin (slabBox d N))
example : e ∈ SL.H d N ↔ e.2.2 = true ∨ phaseMove e.1.val e.2 ∉ cube d N := H_mem e
example : e ∈ SL.E d N r ↔ e ∈ SL.H d N ∧
    e.1.val ∈ cube d r ∧ phaseMove e.1.val e.2 ∈ cube d r := E_mem e
example (k : Fin d) : ((embed d N i k).val : ℤ) = i.val k + N := embed_val i k
example (hx : phaseMove e.1.val e.2 ∈ cube d N) :
    phaseMove (revLabel e hx).1.val (revLabel e hx).2 = e.1.val := revLabel_value hx
example (hr : r ≤ N) :
    logWt p0 q0 K (SL.E d N r) x = logWt p0 q0 (K/2) (directed d N r) x :=
  half_directed hr K x
example (hr : r ≤ N) :
    logWt p0 q0 (K/2) (directed d N r) x = field K (bonds (cube d r)) (x ∘ incl d hr) :=
  directed_field hr K x
example (hr : r ≤ N) (hi : i.val ∈ cube d r) (hj : j.val ∈ cube d r) :
    SL.corr p0 q0 K (SL.E d N r) (some i) (some j) = finiteCorr K (cube d r) i.val j.val :=
  ghost_free K hr i j hi hj
example (k : Fin d) (a : Bool) :
    rooted y (q0 (i,k,a)) = slabBoxEntry true y (embed d N i) k a := rooted_entry y i k a
example : 2 * logWt p0 q0 K (SL.H d N) x =
    ∑ e : Label d N, K * (spinSign (x (p0 e)) *
      (spinSign (x (q0 e)) + if phaseMove e.1.val e.2 ∈ cube d N then 0 else spinSign (x none))) :=
  full_double K x
example : logWt p0 q0 (β*J) (SL.H d N) (rooted y) = -β * slabBoxHamiltonian J true y :=
  rooted_log J β y
example (b : Bool) : logWt p0 q0 (β*J) (SL.H d N) (ungauge d N (b,y)) =
    -β * slabBoxHamiltonian J true y := gauge_log J β (b,y)
example : SL.corr p0 q0 (β*J) (SL.H d N) (some i) none = sitePlus J β (embed d N i) :=
  ghost_site J β i
example (hi : i.val = 0) :
    SL.corr p0 q0 (β*J) (SL.H d N) (some i) none = boxPlus d J β N := ghost_centre J β i hi
example : multiplicity i = ∑ k : Fin d,
    ((if embed d N i k = Fin.last (2*N) then 1 else 0) +
     (if embed d N i k = 0 then 1 else 0)) := ghost_faces i
example (v : ↥(cube d 0)) : multiplicity v = 2*d := singleton_multiplicity v
example : ((SL.H d N).filter fun e => q0 e = none).card = 2*d*(2*N+1)^(d-1) := ghost_degree d N
end



section
open IsingStability.Stopped.Susc IsingStability.Stopped.Susc.Free
open IsingStability.Stopped.Susc.Free.SL
open Filter Topology
variable {d n m L R : ℕ} {J h β β' βc κ K W : ℝ}
    (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : β ≤ β') (hk : 0 ≤ κ)
    (hc : IsGLB (orderedSet d J) βc) (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (v : slabBox d m) (hv : ∀ j, n ≤ (v j).val ∧ (v j).val+n ≤ 2*m)

example : sitePlus J β (slabBoxCentre d n) = boxPlus d J β n := sitePlus_centre d n J β
example : translateBox v hv (slabBoxCentre d n) = v := translateBox_centre v hv
example (i : slabBox d n) (x : Spin (slabBox d n)) (y : Spin (slabBox d m))
    (hxy : ∀ j, y (translateBox v hv j) ≤ x j) :
    slabBoxProb J β true (translateBox v hv i) y ≤ slabBoxProb J β true i x :=
  translateBox_prob v hv hJ hb i x y hxy
example : sitePlus J β v ≤ boxPlus d J β n := sitePlus_le hJ hb v hv
example (x : Spin (slabBox d n)) :
    -β * slabBoxHamiltonian J true x =
      IsingStability.Stopped.Susc.Free.SL.exponent Finset.univ stubObs stubWeight (β*J) x :=
  stub_energy J β x
example : 0 ≤ sitePlus J β v := sitePlus_nonneg hJ hb v
example : sitePlus J β v ≤ sitePlus J β' v := sitePlus_mono hJ hb ht v
example : 0 ≤ boxPlus d J β n := boxPlus_nonneg hJ hb d n
example : boxPlus d J β n ≤ boxPlus d J β' n := boxPlus_mono hJ hb ht d n
example : 0 ≤ slabMStar d J β := slabMStar_nonneg hJ hb d
example : slabMStar d J β ≤ slabMStar d J β' := slabMStar_mono hJ hb ht d
example (h' : βc < β) : 0 < slabMStar d J β := order_above hJ hc h'
example (h' : β < βc) : slabMStar d J β = 0 := order_below hJ hc hb h'
example : ∀ᶠ b in 𝓝[>] βc, 0 < slabMStar d J b := order_right hJ hc
example : ∃ᶠ b in 𝓝[>] βc, 0 < slabMStar d J b := order_frequent hJ hc
example : Critical d J βc := glb_critical hJ hc hf
example : criticalBeta d J = ⊤ ↔ orderedSet d J = ∅ := criticalBeta_top
example : criticalBeta d J = ENNReal.ofReal βc := glb_eq hc
example (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    StaticInput d J β := excluded_static hJ hb hf he
example : 0 < criticalBeta d J := criticalBeta_pos hd hJ hf
example (hf' : ∀ b : ℝ, 0 ≤ b → Cut 1 J b) : criticalBeta 1 J = ⊤ := criticalBeta_chain hJ hf'
example (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 := cut_region hd hJ hb hk hf hp
example (hJ' : 0 < J)
    (hp : 0 < β → h ≠ 0 → PointCDR d (β*J) |β*h|)
    (hm : 0 < β → h ≠ 0 → MOResetConditions d J h β → MOWeakMixing d J h β →
      MeanRelaxation (phaseMean d J h β))
    (hz : 2 ≤ d → h = 0 → 0 < β → ENNReal.ofReal β < criticalBeta d J →
      MOResetConditions d J 0 β → MeanRelaxation (phaseMean d J 0 β)) :
    ExtendedTorus d J h β κ := cut_extended hd hJ' hb hk hf hp hm hz
example : Charged d (βc*J) (2*(d:ℝ)*(βc*J)) := glb_flux hJ hc hf
variable (hK : 0 ≤ K) (hK' : K ≤ β*J) (hw : Charged d K W) (hl : 3 ≤ L)
example : 0 < W := charged_pos hK hw
example : 1 + (R:ℝ)/W ≤ ∑ z ∈ cube d R, finiteCorr K (cube d R) 0 z := shell_mass hK hw R
example (hr : 2*R+1 ≤ L) (i : TorusSite d L) :
    1 + (R:ℝ)/W ≤ ∑ j, corr J β i j := charged_row hK hK' hw hl hr i
example (hr : 2*R+1 ≤ L) : 1 + (R:ℝ)/W ≤ chi d L J β := charged_chi hK hK' hw hl hr
example : mswSpectralGap d L (β*J) ≤ (timeFactor L W)⁻¹ := charged_gap hK hK' hw hl
example {t : ℝ} (ht' : 0 ≤ t) :
    Real.exp (-t / timeFactor L W) ≤ gibbsDistance d L J 0 β κ t :=
  charged_distance hk hK hK' hw hl ht'
example {δ : ℝ} (hδ : 0 < δ) :
    Real.log (1/δ) * timeFactor L W ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ :=
  charged_mixing hJ hb hk hK hK' hw hl hδ
example : Real.log 2 * timeFactor L W ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  charged_time hJ hb hk hK hK' hw hl
end


section
open IsingStability.Stopped.Susc.Free.SL
open scoped symmDiff
variable {V L : Type} [DecidableEq L] {p q : L → V} {H E T A B D P : Finset L}
  {a b u : V} {S : V → Prop} {t : ℝ} {e : L} {U : Set V}
example (x : Spin V) :
    char p q (A ∆ B) x = char p q A x * char p q B x := char_toggle p q A B x
example (h : Sources p q A a b) (h' : Sources p q B b u) :
    Sources p q (A ∆ B) a u := char_append h h'
example (w : Walk p q D a u U P) : P ⊆ D ∧ Sources p q P a u := walk_parity w
example (he : e ∈ D) :
    Joined p q D a (p e) ↔ Joined p q D a (q e) := joined_edge p q a he
example (hg : Joined p q D a u) : ∃ R, Walk p q D a u R (route p q D a u) := route_spec hg
example (h : e ∉ E) :
    singles E ((A ∆ P).erase e) (B ∆ P) = singles E A B := singles_change h A B P
example (hp : P ⊆ A ∆ B) :
    (A ∆ P).card + (B ∆ P).card = A.card + B.card := change_size hp
example (h : Exit p q E T a A B e) :
    recoverPair p q E a e (switchPair p q E a e A B) = (A,B) := switch_recover h
example (h : Exit p q E T a A B e) :
    let Y := switchPair p q E a e A B
    t ^ A.card * t ^ B.card = t * (t ^ Y.1.card * t ^ Y.2.card) := switch_weight h t
example (he : E ⊆ H) (h : Exit p q E T a A B e)
    (hA : A ∈ sector p q H a b) (hB : B ∈ sector p q E a a) :
    switchPair p q E a e A B ∈ sector p q H (q e) b ×ˢ sector p q E a (p e) :=
  switch_mem he h hA hB
example (ha : S a) (hb : ¬ S b)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e))
    (hA : A ∈ sector p q H a b) (hB : B ∈ sector p q E a a) :
    ∃ i, Exit p q E T a A B i := exit_exists ha hb hi hx hA hB
example (ht : 0 ≤ t) (ha : S a) (hb : ¬ S b) (he : E ⊆ H)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    Z p q t H a b * Z p q t E a a ≤
      ∑ e ∈ T, t * Z p q t E a (p e) * Z p q t H (q e) b :=
  switch_le ht ha hb he hi hx
example (h : Exit p q E T a A B e) :
    let Y := switchPair p q E a e A B
    powers A B = restore e (powers Y.1 Y.2) := switch_powers h
example (F : (L → ℕ) → ℝ) (hf : ∀ m, 0 ≤ F m)
    (ha : S a) (hb : ¬ S b) (he : E ⊆ H)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    (∑ A ∈ sector p q H a b, ∑ B ∈ sector p q E a a, F (powers A B)) ≤
      ∑ e ∈ T, ∑ A ∈ sector p q H (q e) b, ∑ B ∈ sector p q E a (p e),
        F (restore e (powers A B)) :=
  switch_functional F hf ha hb he hi hx
example (m : L → ℕ)
    (ha : S a) (hb : ¬ S b) (he : E ⊆ H)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    let F := fun w : L → ℕ => Set.indicator {m} (fun _ => (1 : ℝ)) w
    (∑ A ∈ sector p q H a b, ∑ B ∈ sector p q E a a, F (powers A B)) ≤
      ∑ e ∈ T, ∑ A ∈ sector p q H (q e) b, ∑ B ∈ sector p q E a (p e),
        F (restore e (powers A B)) :=
  switch_coefficient m ha hb he hi hx
end


