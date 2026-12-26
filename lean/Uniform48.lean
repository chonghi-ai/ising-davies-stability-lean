import Theorem52
import ThermoConverse
import TorusPair
import Block32Main

/-!
# Uniform stability, first installment

The four imports above are from the frozen project. This module provides
the v4 family definitions, the two implications from (D), finite classical
tests and the closure argument for zero-field limits. It also separates
the missing estimates from the geometric corollaries.

The archived verification table is keyed to declaration names.
-/

/- Section 1 · Family48 -/
/-! Uniformity for the equal transverse bath, v4 Theorem 1.2.
The critical inverse temperature is an extended real parameter here.
The physical specialization is a separate goal. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

structure Model where
  J : ℝ
  h : ℝ
  β : ℝ
  hJ : 0 < J
  hb : 0 ≤ β

def K (m : Model) : ℝ := m.β * m.J

def H (m : Model) : ℝ := m.β * |m.h|

def imageKH (F : Set Model) : Set (ℝ × ℝ) := (fun m => (K m, H m)) '' F

def deficit (d : ℕ) (m : Model) : ℝ := 2 * (d : ℝ) * K m - H m

def Avoids (kc : ENNReal) (F : Set Model) : Prop :=
  ∀ x : ℝ, (x, (0:ℝ)) ∈ closure (imageKH F) → ENNReal.ofReal x < kc

def Bounded (d : ℕ) (F : Set Model) : Prop :=
  ∃ M : ℝ, ∀ m ∈ F, deficit d m ≤ M

def Region (d : ℕ) (kc : ENNReal) (F : Set Model) : Prop :=
  Avoids kc F ∧ Bounded d F

def Relax (d : ℕ) (F : Set Model) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m ∈ F, ∀ t : ℝ, 0 ≤ t →
    uInfinity d m.J m.h m.β t ≤ C * Real.exp (-c*t)

def Rapid (d : ℕ) (κ : ℝ) (F : Set Model) : Prop :=
  ∃ a q : ℝ, 0 < a ∧ 0 < q ∧ ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L →
    gibbsHalfTime d m.J m.h m.β κ L ≤ polyTime d L a q

def Stable (d : ℕ) (κ : ℝ) (F : Set Model) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      AllPerturbations d L m.J m.h m.β κ ε M (C * ((L^d : ℕ) : ℝ)) c

def Characterization (d : ℕ) (κ : ℝ) (kc : ENNReal) (F : Set Model) : Prop :=
  (Region d kc F ↔ Relax d F) ∧ (Relax d F ↔ Rapid d κ F) ∧
    (Rapid d κ F ↔ Stable d κ F)

end
end IsingStability.Stopped.Family48

/- Section 2 · Ref48 -/
/-! The zero amplitude is allowed at every positive budget. Retain the
same prefactor and rate for all members and sizes. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

theorem stable_reference {d : ℕ} {κ : ℝ} {F : Set Model} (hs : Stable d κ F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L →
      ExponentialMixing (referenceGen d L m.J m.h m.β κ) (C * ((L^d : ℕ) : ℝ)) c := by
  obtain ⟨ε₀,C,c,hε,hC,hc,hu⟩ := hs 1 zero_lt_one
  refine ⟨C,c,hC,hc,?_⟩
  intro m hm L hL
  let P : Empty → TorusSite d L → Prop := fun _ _ => False
  let T : ∀ a, EndBlock (Spin {x // P a x}) := fun a => a.elim
  have hload : WeightBound P (perturbWeight P T) 1 := by
    intro j
    simp [siteLoad]
  simpa only [familyGen, zero_smul, add_zero, referenceGen] using
    hu m hm L hL 0 le_rfl hε.le Empty P T (fun a => a.elim) hload

end
end IsingStability.Stopped.Family48

/- Section 3 · Log48 -/
/-! Uniform logarithmic times at an arbitrary volume prefactor. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

theorem log_scale (d L : ℕ) (hL : 3 ≤ L) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    max 0 (Real.log (C * ((L^d : ℕ) : ℝ) / (1/2)) / c) ≤
      polyTime d L ((|Real.log (2*C)| + 1)/c) 1 := by
  have hN : (1:ℝ) ≤ ((L^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow d L (by omega)
  have hN' := zero_lt_one.trans_le hN
  refine max_le (polyTime_pos d L _ 1 hL (by positivity)).le ?_
  unfold polyTime
  rw [Real.rpow_one, show C * ((L^d : ℕ) : ℝ) / (1/2) = 2*C * ((L^d : ℕ) : ℝ) by ring,
    Real.log_mul (by positivity : 2*C ≠ 0) hN'.ne', Real.log_mul (Real.exp_pos _).ne' hN'.ne',
    Real.log_exp, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  linarith only [le_abs_self (Real.log (2*C)),
    mul_nonneg (abs_nonneg (Real.log (2*C))) (Real.log_nonneg hN)]

theorem ref_log {d L : ℕ} (hL : 3 ≤ L) {J h β κ C c : ℝ}
    (hk : 0 ≤ κ) (hC : 0 < C) (hc : 0 < c)
    (hm : ExponentialMixing (referenceGen d L J h β κ) (C * ((L^d : ℕ) : ℝ)) c) :
    gibbsHalfTime d J h β κ L ≤ polyTime d L ((|Real.log (2*C)| + 1)/c) 1 := by
  exact (exp_mixing_time_bound _ (zero_gen_gkls J h β κ hk) _ c (by positivity) hc hm
    _ (gibbs_stationary hL J h β κ hk) (1/2) (by norm_num)).trans (log_scale d L hL C c hC hc)

/-- The constants are chosen once, before choosing a model or a side length. -/
theorem stable_log {d : ℕ} {κ : ℝ} {F : Set Model} (hk : 0 ≤ κ) (hs : Stable d κ F) :
    ∃ a : ℝ, 0 < a ∧ ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L →
      gibbsHalfTime d m.J m.h m.β κ L ≤ polyTime d L a 1 := by
  obtain ⟨C,c,hC,hc,hm⟩ := stable_reference hs
  refine ⟨(|Real.log (2*C)| + 1)/c,by positivity,?_⟩
  intro m hmem L hL
  exact ref_log hL hk hC hc (hm m hmem L hL)

/-- Theorem 1.2, (D) implies (C), with the logarithmic exponent one. -/
theorem stable_rapid {d : ℕ} {κ : ℝ} {F : Set Model} (hk : 0 ≤ κ) (hs : Stable d κ F) :
    Rapid d κ F := by
  obtain ⟨a,ha,ht⟩ := stable_log hk hs
  exact ⟨a,1,ha,zero_lt_one,ht⟩

end
end IsingStability.Stopped.Family48

/- Section 4 · Relax48 -/
/-! Transfer from a single finite-volume bound for the entire family.
No normalization to a prescribed prefactor such as 8 is required. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

def familyConstant (d : ℕ) (C c q : ℝ) : ℝ :=
  C * (2 * thermoSlope d c / ((c-q)/(d:ℝ)) + 7)^d + 1

variable {d : ℕ} {κ : ℝ} {F : Set Model}

theorem familyConstant_pos (hd : 0 < d) {C c q : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hq : q < c) : 0 < familyConstant d C c q := by
  have hm := thermoSlope_pos d c hc
  have h := sub_pos.mpr hq
  unfold familyConstant
  positivity

theorem transfer_rate (hd : 0 < d) (m : Model) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hu : ∀ (L : ℕ) (hL : 3 ≤ L) (t : ℝ), 0 ≤ t →
      uTorus d L hL m.J m.h m.β t ≤ C * ((L^d : ℕ) : ℝ) * Real.exp (-c*t))
    (q : ℝ) (hq : q < c) (t : ℝ) (ht : 0 ≤ t) :
    uInfinity d m.J m.h m.β t ≤ familyConstant d C c q * Real.exp (-q*t) := by
  let γ := (c-q)/(d:ℝ)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hq) (by positivity)
  have he : (d:ℝ)*γ ≤ c-q := (mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).le
  have hp := torus_pair_comparison hd m.J m.h m.β m.hJ.le m.hb
  obtain ⟨L,hL,hL',hw⟩ := thermo_window hp c hc t ht
  have hvol := mul_le_mul_of_nonneg_left (thermo_volume_bound d L c q γ t hc hγ ht he hL') hC.le
  have hterm : Real.exp (-c*t) ≤ Real.exp (-q*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq.le) ht)
  change uInfinity d m.J m.h m.β t ≤ (C*(2*thermoSlope d c/γ+7)^d+1)*Real.exp (-q*t)
  linarith only [(abs_le.mp hw).1, hu L hL t ht, hvol, hterm]

theorem stable_rates (hd : 0 < d) (hk : 0 ≤ κ) (hs : Stable d κ F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ q : ℝ, q < c → ∀ m ∈ F, ∀ t : ℝ, 0 ≤ t →
      uInfinity d m.J m.h m.β t ≤ familyConstant d C c q * Real.exp (-q*t) := by
  obtain ⟨C,c,hC,hc,hu⟩ := stable_reference hs
  refine ⟨C,c,hC,hc,?_⟩
  intro q hq m hm
  refine transfer_rate hd m hC hc ?_ q hq
  intro L hL t ht
  obtain ⟨σ,_,unique,hmix⟩ := hu m hm L hL
  rw [← unique _ (gibbs_stationary hL m.J m.h m.β κ hk)] at hmix
  exact (uTorus_le_distance d L hL m.J m.h m.β κ t hk ht).trans (hmix t ht)

theorem stable_relax (hd : 0 < d) (hk : 0 ≤ κ) (hs : Stable d κ F) : Relax d F := by
  obtain ⟨C,c,hC,hc,hu⟩ := stable_rates hd hk hs
  have hq : c/2 < c := by linarith
  exact ⟨_,c/2,familyConstant_pos hd hC hc hq,by positivity,hu (c/2) hq⟩

end
end IsingStability.Stopped.Family48

/- Section 5 · Ray48 -/
/-! Geometry of Theorem 1.2(A), including the endpoint of (1.6).
The critical inverse temperature stays extended throughout.
No assertion about a generator at infinite inverse temperature is used.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

def ray (J h : ℝ) : Set Model := {m | m.J = J ∧ m.h = h}

theorem ray_nonempty {J : ℝ} (hJ : 0 < J) (h : ℝ) : (ray J h).Nonempty :=
  ⟨⟨J, h, 0, hJ, le_rfl⟩, rfl, rfl⟩

theorem region_top_iff {d : ℕ} {F : Set Model} : Region d ⊤ F ↔ Bounded d F :=
  ⟨And.right, fun h => ⟨fun _ _ => ENNReal.ofReal_lt_top, h⟩⟩

theorem region_line {F : Set Model} {K₀ : ℝ} (hK : ∀ m ∈ F, K m ≤ K₀) :
    Region 1 ⊤ F := by
  refine region_top_iff.mpr ⟨2 * K₀, ?_⟩
  intro m hm
  have hp : 0 ≤ H m := mul_nonneg m.hb (abs_nonneg _)
  rw [deficit, Nat.cast_one, mul_one]
  exact (sub_le_self _ hp).trans (mul_le_mul_of_nonneg_left (hK m hm) (by norm_num))

/-- The finite zero-field boundary cannot be met above criticality
if every member lies in the closed strong-field half plane. -/
theorem closure_strong {d : ℕ} (hd : 0 < d) {kc : ENNReal} (hc : 0 < kc)
    {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, 2 * (d:ℝ) * p.1 ≤ p.2)
    {x : ℝ} (hx : (x, (0:ℝ)) ∈ closure S) : ENNReal.ofReal x < kc := by
  have hclosed : IsClosed {p : ℝ × ℝ | 2 * (d:ℝ) * p.1 ≤ p.2} :=
    isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  have hle : 2 * (d:ℝ) * x ≤ 0 := closure_minimal (fun z hz => hS z hz) hclosed hx
  have hnonpos : x ≤ 0 := by
    by_contra! hpos
    exact (not_lt.mpr hle) (by positivity)
  exact (ENNReal.ofReal_le_ofReal hnonpos).trans_lt (by simpa only [ENNReal.ofReal_zero] using hc)

/-- Below threshold there is an explicit finite inverse temperature
violating each proposed common upper bound, of either sign. -/
theorem ray_escape {d : ℕ} {J h : ℝ} (hlt : |h| < 2 * (d:ℝ) * J) (M : ℝ) :
    ∃ β : ℝ, 0 < β ∧ M < 2 * (d:ℝ) * (β * J) - β * |h| := by
  let a := 2 * (d:ℝ) * J - |h|
  have ha : 0 < a := sub_pos.mpr hlt
  let β := (|M| + 1) / a
  refine ⟨β, div_pos (by positivity) ha, ?_⟩
  calc
    M < |M| + 1 := lt_of_le_of_lt (le_abs_self M) (lt_add_one _)
    _ = β * a := (div_mul_cancel₀ _ ha.ne').symm
    _ = 2 * (d:ℝ) * (β * J) - β * |h| := by unfold a; ring

theorem region_strong {d : ℕ} (hd : 0 < d) {kc : ENNReal} (hc : 0 < kc)
    {F : Set Model} (hs : ∀ m ∈ F, 2 * (d:ℝ) * K m ≤ H m) : Region d kc F := by
  have hi : ∀ p ∈ imageKH F, 2 * (d:ℝ) * p.1 ≤ p.2 := by
    rintro _ ⟨m, hm, rfl⟩
    exact hs m hm
  exact ⟨fun _ hx => closure_strong hd hc hi hx, 0, fun m hm => sub_nonpos.mpr (hs m hm)⟩

/-- The exact deficit of one member, with no sign restriction on the field. -/
theorem deficit_eq (d : ℕ) (m : Model) :
    deficit d m = m.β * (2 * (d:ℝ) * m.J - |m.h|) := by
  unfold deficit K H
  ring

theorem region_ray_iff {d : ℕ} (hd : 0 < d) {kc : ENNReal} (hc : 0 < kc)
    {J : ℝ} (hJ : 0 < J) (h : ℝ) : Region d kc (ray J h) ↔ 2 * (d:ℝ) * J ≤ |h| := by
  constructor
  · rintro ⟨_, M, hM⟩
    by_contra! hlt
    obtain ⟨β, hb, hbad⟩ := ray_escape hlt M
    exact hbad.not_ge (hM ⟨J, h, β, hJ, hb.le⟩ ⟨rfl, rfl⟩)
  · intro hs
    refine region_strong hd hc ?_
    intro m hm
    have hδ : deficit d m ≤ 0 := by
      rw [deficit_eq, hm.1, hm.2]
      exact mul_nonpos_of_nonneg_of_nonpos m.hb (sub_nonpos.mpr hs)
    exact sub_nonpos.mp hδ

/-- Even for a weak nonzero field, every part of the ray with a finite
upper bound on inverse temperature obeys the two geometric conditions. -/
theorem region_ray_truncated (d : ℕ) {kc : ENNReal} (hc : 0 < kc)
    {F : Set Model} {J h T : ℝ} (hh : h ≠ 0) (hr : F ⊆ ray J h)
    (hT : ∀ m ∈ F, m.β ≤ T) : Region d kc F := by
  constructor
  · have hclosed : IsClosed {p : ℝ × ℝ | p.1 * |h| = p.2 * J} :=
      isClosed_eq (continuous_fst.mul continuous_const) (continuous_snd.mul continuous_const)
    have hsub : imageKH F ⊆ {p : ℝ × ℝ | p.1 * |h| = p.2 * J} := by
      rintro _ ⟨m, hm, rfl⟩
      change (m.β * m.J) * |h| = (m.β * |m.h|) * J
      rw [(hr hm).1, (hr hm).2]
      ring
    intro x hx
    have heq : x * |h| = 0 * J := closure_minimal hsub hclosed hx
    rw [zero_mul] at heq
    rw [(mul_eq_zero.mp heq).resolve_right (abs_ne_zero.mpr hh), ENNReal.ofReal_zero]
    exact hc
  · refine ⟨2 * (d:ℝ) * (T * J), ?_⟩
    intro m hm
    have hp : 0 ≤ H m := mul_nonneg m.hb (abs_nonneg _)
    have hK : K m ≤ T * J := by
      rw [← (hr hm).1]
      exact mul_le_mul_of_nonneg_right (hT m hm) m.hJ.le
    exact (sub_le_self _ hp).trans (mul_le_mul_of_nonneg_left hK (by positivity))

end
end IsingStability.Stopped.Family48

/- Section 6 · Transfer48 -/
/-! A consequence of (C) at physical models approximated at fixed
classical tests. Each test may use a different approximating sequence.
This argument makes no continuity assumption on Davies projections. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open Filter Topology
noncomputable section

def InGapClosure (d : ℕ) (F : Set Model) (m : Model) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (t : ℝ), 0 ≤ t →
    uTorus d L hL m.J m.h m.β t ∈
      closure ((fun z : Model => uTorus d L hL z.J z.h z.β t) '' F)

theorem mem_gap_closure (d : ℕ) {F : Set Model} {m : Model} (hm : m ∈ F) :
    InGapClosure d F m :=
  fun _ _ _ _ => subset_closure ⟨m,hm,rfl⟩

/-- In particular, if a family has uniform polylogarithmic mixing times,
the same classical bound applies at every member of the family and its
scalar test limits. -/
theorem rapid_heat_hull {d : ℕ} {κ : ℝ} {F : Set Model} (hk : 0 ≤ κ)
    (hs : Rapid d κ F) :
    ∃ a q : ℝ, 0 < a ∧ 0 < q ∧ ∀ m : Model, InGapClosure d F m →
      HeatDecay d m.J m.h m.β (fun L => polyTime d L a q) := by
  obtain ⟨a,q,ha,hq,hu⟩ := hs
  refine ⟨a,q,ha,hq,fun m hm => ⟨fun L hL => polyTime_pos d L a q hL ha,?_⟩⟩
  intro L hL T hT hτ t ht
  have hb : (fun z : Model => uTorus d L hL z.J z.h z.β t) '' F ⊆
      Set.Iic ((1/2:ℝ)^⌊t/T⌋₊) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (quantum_heat_decay d z.J z.h z.β κ z.hJ.le z.hb hk).bound
      L hL T hT ((hu z hz L hL).trans hτ) t ht
  exact closure_minimal hb isClosed_Iic (hm L hL t (hT.le.trans ht))

/-- The common time budget makes the comparison term small on every
linear sequence of comparison tori, for this physical model. -/
theorem heat_poly_decay {d : ℕ} (m : Model) {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hh : HeatDecay d m.J m.h m.β (fun L => polyTime d L a q)) (s : ℕ) :
    Tendsto (fun n : ℕ => boxVol d (s*n) * comparisonGap d s m.J m.h m.β n)
      atTop (𝓝 0) := by
  let u := fun n : ℕ => polyTime d (2*s*n+3) a q
  have hp : ∀ᶠ n in atTop, 0 < u n :=
    .of_forall fun _ => polyTime_pos _ _ _ _ (by omega) ha
  have ho := polyTime_slow d s a q ha hq
  refine squeeze_zero' ?_ ?_ (floor_box_decay d s u hp ho)
  · exact .of_forall fun n => mul_nonneg (boxVol_pos _ _).le
      (uTorus_mem d (2*s*n+3) (by omega) m.J m.h m.β n m.hJ.le m.hb (Nat.cast_nonneg n)).1
  filter_upwards [hp, slow_eventually_le u hp ho] with n hn ht
  exact mul_le_mul_of_nonneg_left
    (hh.bound (2*s*n+3) (by omega) (u n) hn le_rfl n ht) (boxVol_pos _ _).le

/-- The resulting stability conclusion is pointwise in the candidate
model. It does not assert common perturbation constants. -/
theorem rapid_closure_stable {d : ℕ} {κ : ℝ} {F : Set Model}
    (hd : 0 < d) (hk : 0 ≤ κ) (hs : Rapid d κ F)
    (m : Model) (hm : InGapClosure d F m) :
    StableForAllBudgets d m.J m.h m.β κ := by
  obtain ⟨a,q,ha,hq,hh⟩ := rapid_heat_hull hk hs
  intro M hM
  let s := originalSlope d κ M
  have hlim := comparison_majorant_zero d s _ (dephasingRate_pos d m.J m.h m.β κ hk) _
    (heat_poly_decay m ha hq (hh m hm) s)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  have hl : 2*(s*n)+3 ≤ 2*s*n+3 := by rw [mul_assoc]
  exact (finite_size_criterion_nat hd (s*n) hl m.J m.h m.β κ m.hJ.le m.hb hk M hM
    n hn rfl hn'.le).uniform

end
end IsingStability.Stopped.Family48

/- Section 7 · Physical48 -/
/-! Infinite-volume interpretation and transfer to fixed physical models. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open Filter Topology ClockGrid.Schedule.Origin
noncomputable section

variable {d : ℕ} {κ : ℝ} {F : Set Model}

def Physical (hd : 0 < d) (F : Set Model) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m ∈ F, ∀ t : ℝ, 0 ≤ t →
    atTime hd m.hJ.le m.hb m.h t ≤ C * Real.exp (-c*t)

theorem atTime_eq_limit (hd : 0 < d) (m : Model) (t : ℝ) (ht : 0 ≤ t) :
    atTime hd m.hJ.le m.hb m.h t = uInfinity d m.J m.h m.β t := by
  unfold atTime
  rw [(lemma61 hd m.hJ.le m.hb m.h _ 1 le_rfl 5 le_rfl).1]
  exact congrArg (uInfinity d m.J m.h m.β) (max_eq_left ht)

theorem physical_iff (hd : 0 < d) : Physical hd F ↔ Relax d F := by
  constructor
  · rintro ⟨C,c,hC,hc,hu⟩
    exact ⟨C,c,hC,hc,fun m hm t ht => (atTime_eq_limit hd m t ht).ge.trans (hu m hm t ht)⟩
  · rintro ⟨C,c,hC,hc,hu⟩
    exact ⟨C,c,hC,hc,fun m hm t ht => (atTime_eq_limit hd m t ht).le.trans (hu m hm t ht)⟩

theorem stable_physical (hd : 0 < d) (hk : 0 ≤ κ) (hs : Stable d κ F) :
    Physical hd F :=
  (physical_iff hd).mpr (stable_relax hd hk hs)

/-- Approximation is needed separately at each finite classical test.
The limiting envelope is preserved with its original constants. -/
theorem hull_bound (hd : 0 < d) {m : Model} (hm : InGapClosure d F m)
    {t A : ℝ} (ht : 0 ≤ t) (hA : ∀ z ∈ F, uInfinity d z.J z.h z.β t ≤ A) :
    uInfinity d m.J m.h m.β t ≤ A := by
  have hp (z : Model) := torus_pair_comparison hd z.J z.h z.β z.hJ.le z.hb
  have he : Tendsto (fun R : ℕ => A + speedTerm d R t + speedTerm d R t) atTop (𝓝 A) := by
    have hz := speedTerm_tendsto_zero d t
    simpa only [add_zero] using (hz.const_add A).add hz
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop (1:ℕ)] with R hR
  let L := 2*R+3
  have hL : 3 ≤ L := by unfold L; omega
  have hu (z : Model) := abs_le.mp (uInfinity_bound (hp z) t ht R hR L le_rfl)
  have hs : (fun z : Model => uTorus d L hL z.J z.h z.β t) '' F ⊆
      Set.Iic (A + speedTerm d R t) := by
    rintro _ ⟨z,hz,rfl⟩
    change uTorus d L hL z.J z.h z.β t ≤ A + speedTerm d R t
    linarith only [(hu z).2,hA z hz]
  have hb : uTorus d L hL m.J m.h m.β t ≤ A + speedTerm d R t :=
    closure_minimal hs isClosed_Iic (hm L hL t ht)
  linarith only [(hu m).1,hb]

theorem relax_hull (hd : 0 < d) (hs : Relax d F) :
    Relax d {m | InGapClosure d F m} := by
  obtain ⟨C,c,hC,hc,hu⟩ := hs
  exact ⟨C,c,hC,hc,fun _ hm t ht => hull_bound hd hm ht (fun z hz => hu z hz t ht)⟩

end
end IsingStability.Stopped.Family48

/- Section 8 · Test48 -/
/-! A single finite classical test, common to the entire family.
This is a necessary condition and uses only equal transverse couplings. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open Filter Topology
noncomputable section

variable {d : ℕ} {κ : ℝ} {F : Set Model}

def HalfTest (d : ℕ) (F : Set Model) : Prop :=
  ∃ L : ℕ, ∃ hL : 3 ≤ L, ∃ t : ℝ, 0 < t ∧ ∀ m ∈ F,
    uTorus d L hL m.J m.h m.β t ≤ 1/2

/-- Choose the time first, then the radius from the parameter-independent tail. -/
theorem relax_half_test (hd : 0 < d) (hs : Relax d F) : HalfTest d F := by
  obtain ⟨C,c,_,hc,hu⟩ := hs
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((decay_limit C c hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  obtain ⟨R,hR,hb⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((speedTerm_tendsto_zero d t).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  refine ⟨2*R+3,by omega,t,ht,?_⟩
  intro m hm
  have hp := torus_pair_comparison hd m.J m.h m.β m.hJ.le m.hb
  have hh := (abs_le.mp (uInfinity_bound hp t ht.le R hR (2*R+3) le_rfl)).2
  have h1 : C * Real.exp (-c*t) < 1/4 := he
  have h2 : speedTerm d R t < 1/4 := hb
  linarith only [hh,h1,h2,hu m hm t ht.le]

/-- Under (C) the side can be fixed at three, including equality at the time bound. -/
theorem rapid_half_three (hk : 0 ≤ κ) (hs : Rapid d κ F) :
    ∃ t : ℝ, 0 < t ∧ ∀ m ∈ F, uTorus d 3 le_rfl m.J m.h m.β t ≤ 1/2 := by
  obtain ⟨a,q,ha,_,hu⟩ := rapid_heat_hull hk hs
  let t := polyTime d 3 a q
  have ht : 0 < t := polyTime_pos d 3 a q le_rfl ha
  refine ⟨t,ht,?_⟩
  intro m hm
  have he := (hu m (mem_gap_closure d hm)).bound 3 le_rfl t ht le_rfl t le_rfl
  simpa only [div_self ht.ne', Nat.floor_one, pow_one] using he

theorem half_test (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F) : HalfTest d F := by
  rcases h with hr | hr
  · exact relax_half_test hd hr
  · exact ⟨3,le_rfl,rapid_half_three hk hr⟩

end
end IsingStability.Stopped.Family48

/- Section 9 · Reduction48 -/
/-! Obligations left after the two unconditional implications from (D).
The hypotheses in this file are explicit. In particular no lower bound
on the polarised starts or critical input is postulated as an axiom. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

variable {d : ℕ} {κ : ℝ} {kc : ENNReal} {F : Set Model}

/-- The linear consequence of the finite no-flip estimate suffices here. -/
def PolarBound (d : ℕ) (F : Set Model) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (t : ℝ), 0 < t → ∀ m ∈ F,
    1 - 2 * ((L^d : ℕ) : ℝ) * t / (1 + Real.exp (2 * deficit d m)) ≤
      uTorus d L hL m.J m.h m.β t

theorem half_bounded (hp : PolarBound d F) (ht : HalfTest d F) : Bounded d F := by
  obtain ⟨L,hL,t,ht,hu⟩ := ht
  refine ⟨2 * ((L^d : ℕ) : ℝ) * t,?_⟩
  intro m hm
  have he := (hp L hL t ht m hm).trans (hu m hm)
  have hdiv : (1/2:ℝ) ≤ 2 * ((L^d : ℕ) : ℝ) * t /
      (1 + Real.exp (2 * deficit d m)) := by linarith only [he]
  have hmul := (le_div_iff₀ (by positivity : 0 < 1 + Real.exp (2 * deficit d m))).mp hdiv
  linarith only [hmul, Real.add_one_le_exp (2 * deficit d m)]

theorem closure_stable (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F)
    (m : Model) (hm : InGapClosure d F m) : StableForAllBudgets d m.J m.h m.β κ := by
  rcases h with hr|hr
  · obtain ⟨C,c,hC,hc,hu⟩ := relax_hull hd hr
    exact stability_of_limit_relaxation hd m.J m.h m.β κ m.hJ.le m.hb hk
      (torus_pair_comparison hd m.J m.h m.β m.hJ.le m.hb) C c hC hc (hu m hm)
  exact rapid_closure_stable hd hk hr m hm

/-- All finite zero-field limits can be represented with J=1.
The requested approximation is only for individual classical tests. -/
def ZeroLimits (d : ℕ) (F : Set Model) : Prop :=
  ∀ (x : ℝ) (hx : 0 ≤ x), (x, (0:ℝ)) ∈ closure (imageKH F) →
    InGapClosure d F ⟨1,0,x,zero_lt_one,hx⟩

def ZeroNecessary (d : ℕ) (κ : ℝ) (kc : ENNReal) : Prop :=
  ∀ x : ℝ, 0 ≤ x → StableForAllBudgets d 1 0 x κ → ENNReal.ofReal x < kc

theorem closure_K_nonneg {x : ℝ} (hx : (x, (0:ℝ)) ∈ closure (imageKH F)) : 0 ≤ x := by
  have hh : imageKH F ⊆ {p : ℝ × ℝ | 0 ≤ p.1} := by
    rintro _ ⟨m,_,rfl⟩
    exact mul_nonneg m.hb m.hJ.le
  exact closure_minimal hh (isClosed_le continuous_const continuous_fst) hx

theorem necessary_region (hd : 0 < d) (hk : 0 ≤ κ)
    (hc : ZeroNecessary d κ kc) (hz : ZeroLimits d F) (hp : PolarBound d F)
    (h : Relax d F ∨ Rapid d κ F) : Region d kc F := by
  refine ⟨?_,half_bounded hp (half_test hd hk h)⟩
  intro x hx
  have h0 := closure_K_nonneg hx
  have hstable := closure_stable hd hk h ⟨1,0,x,zero_lt_one,h0⟩ (hz x h0 hx)
  exact hc x h0 hstable

/-- Exact reduction. The three necessity inputs and the forward
implication are obligations for subsequent batches. -/
theorem reduce_iff (hd : 0 < d) (hk : 0 ≤ κ)
    (hc : ZeroNecessary d κ kc) (hz : ZeroLimits d F) (hp : PolarBound d F) :
    Characterization d κ kc F ↔ (Region d kc F → Stable d κ F) := by
  constructor
  · rintro ⟨ab,bc,cd⟩ a
    exact cd.mp (bc.mp (ab.mp a))
  intro ad
  have ba : Relax d F → Region d kc F :=
    fun b => necessary_region hd hk hc hz hp (.inl b)
  have ca : Rapid d κ F → Region d kc F :=
    fun c => necessary_region hd hk hc hz hp (.inr c)
  exact ⟨⟨fun a => stable_relax hd hk (ad a),ba⟩,
    ⟨fun b => stable_rapid hk (ad (ba b)),fun c => stable_relax hd hk (ad (ca c))⟩,
    ⟨fun c => ad (ca c),stable_rapid hk⟩⟩

/-- The family statement needed at the physical critical temperature. -/
def AllFamilies (d : ℕ) (κ : ℝ) (kc : ENNReal) : Prop :=
  ∀ F : Set Model, F.Nonempty → Characterization d κ kc F

theorem ray_lift (hd : 0 < d) (hc : 0 < kc) (ha : AllFamilies d κ kc)
    {J : ℝ} (hJ : 0 < J) (h : ℝ) :
    Stable d κ (ray J h) ↔ 2 * (d:ℝ) * J ≤ |h| := by
  obtain ⟨ab,bc,cd⟩ := ha _ (ray_nonempty hJ h)
  exact (ab.trans (bc.trans cd)).symm.trans (region_ray_iff hd hc hJ h)

theorem line_lift (ha : AllFamilies 1 κ ⊤) (K₀ : ℝ) (h0 : 0 ≤ K₀) :
    Stable 1 κ {m | K m ≤ K₀} := by
  have hn : {m | K m ≤ K₀}.Nonempty := by
    refine ⟨⟨1,0,0,zero_lt_one,le_rfl⟩,?_⟩
    change (0:ℝ) * 1 ≤ K₀
    simpa only [zero_mul] using h0
  obtain ⟨ab,bc,cd⟩ := ha _ hn
  exact cd.mp (bc.mp (ab.mp (region_line (K₀ := K₀) (fun _ hm => hm))))

end
end IsingStability.Stopped.Family48

/- Section 10 · Axis48 -/
/-! Signed dimensionless fields at finite-torus zero-field limits.
No dependence of a quantum generator on its parameters is needed. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

theorem heat_gap_continuous {V : Type} [Fintype V] [DecidableEq V] (t : ℝ) (i : V) :
    Continuous (fun p : V → Spin V → ℝ => heatGap p t i) := by
  have hQ : Continuous (heatQ (V := V)) := by
    apply continuous_clm_apply.mpr
    intro f
    apply continuous_pi
    intro x
    simp only [heatQ_apply]
    refine continuous_finsetSum _ fun j _ => ?_
    unfold weigh
    fun_prop
  let E := (Spin V → ℝ) →L[ℝ] (Spin V → ℝ)
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  have hc : Continuous (fun p : V → Spin V → ℝ => NormedSpace.exp (t • heatQ p)) := by
    fun_prop
  have he := hc.clm_apply (continuous_const (y := spinObs i))
  exact (((continuous_apply (fun _ => true)).comp he).sub
    ((continuous_apply (fun _ => false)).comp he)).div_const 2

theorem signed_continuous (d L : ℕ) (hL : 3 ≤ L) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => uTorus d L hL p.1 p.2 1 t) := by
  have hc : Continuous (fun p : ℝ × ℝ => torusProb (d := d) (b := L) p.1 p.2 1) := by
    refine continuous_pi fun i => continuous_pi fun σ => ?_
    let a := ∑ j ∈ torusNbr i, spinSign (σ j)
    let f : ℝ × ℝ → ℝ := fun p => -1 * (2 * (p.1 * a + p.2))
    have hf : Continuous f := by unfold f; fun_prop
    have he := (continuous_const (y := (1:ℝ))).add (Real.continuous_exp.comp hf)
    exact he.inv₀ (fun p => ne_of_gt (add_pos zero_lt_one (Real.exp_pos (f p))))
  exact (heat_gap_continuous t (fun _ : Fin d => (⟨0,by omega⟩ : Fin L))).comp hc

theorem signed_scale (d L : ℕ) (hL : 3 ≤ L) (J h β t : ℝ) :
    uTorus d L hL (β*J) (β*h) 1 t = uTorus d L hL J h β t := by
  have hq : torusProb (d := d) (b := L) (β*J) (β*h) 1 = torusProb J h β := by
    funext i σ
    simp only [torusProb, isingProb_tanh, graphField]
    ring_nf
  unfold uTorus
  rw [hq]

theorem zero_limits (d : ℕ) (F : Set Model) : ZeroLimits d F := by
  intro x hx hxF L hL t _
  let f : ℝ × ℝ → ℝ := fun p => uTorus d L hL p.1 p.2 1 t
  let g : ℝ × ℝ → ℝ := fun p => f (p.1,-p.2)
  let C := closure ((fun m : Model => uTorus d L hL m.J m.h m.β t) '' F)
  have hf : Continuous f := signed_continuous d L hL t
  have hg : Continuous g := hf.comp (continuous_fst.prodMk continuous_snd.neg)
  have hc : IsClosed C := isClosed_closure
  have hs : imageKH F ⊆ f ⁻¹' C ∪ g ⁻¹' C := by
    rintro _ ⟨m,hm,rfl⟩
    have hmem : f (K m,m.β*m.h) ∈ C :=
      subset_closure ⟨m,hm,(signed_scale d L hL m.J m.h m.β t).symm⟩
    rcases le_total 0 m.h with hpos|hneg
    · left
      change f (K m,m.β*|m.h|) ∈ C
      rwa [abs_of_nonneg hpos]
    · right
      change f (K m,-(m.β*|m.h|)) ∈ C
      rwa [abs_of_nonpos hneg,mul_neg,neg_neg]
  have hmem := closure_minimal hs ((hc.preimage hf).union (hc.preimage hg)) hxF
  change uTorus d L hL 1 0 x t ∈ C
  rw [← signed_scale d L hL 1 0 x t,mul_one,mul_zero]
  rcases hmem with hm|hm
  · exact hm
  · change f (x,-0) ∈ C at hm
    rw [neg_zero] at hm
    exact hm

end
end IsingStability.Stopped.Family48

/-! Consequences of the verified zero-field approximation.
The only remaining premises of the necessity argument are a fixed
zero-field result and a lower bound for polarised starts. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
variable {d : ℕ} {κ : ℝ} {kc : ENNReal} {F : Set Model}

theorem stable_zero_limit (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F)
    {x : ℝ} (hx : (x,(0:ℝ)) ∈ closure (imageKH F)) :
    StableForAllBudgets d 1 0 x κ := by
  have h0 := closure_K_nonneg hx
  have hstable := closure_stable hd hk h ⟨1,0,x,zero_lt_one,h0⟩ (zero_limits d F x h0 hx)
  exact hstable

theorem avoids_of_zero (hd : 0 < d) (hk : 0 ≤ κ) (hc : ZeroNecessary d κ kc)
    (h : Relax d F ∨ Rapid d κ F) : Avoids kc F :=
  fun x hx => hc x (closure_K_nonneg hx) (stable_zero_limit hd hk h hx)

theorem reduce_two_inputs (hd : 0 < d) (hk : 0 ≤ κ)
    (hc : ZeroNecessary d κ kc) (hp : PolarBound d F) :
    Characterization d κ kc F ↔ (Region d kc F → Stable d κ F) :=
  reduce_iff hd hk hc (zero_limits d F) hp

end
end IsingStability.Stopped.Family48
