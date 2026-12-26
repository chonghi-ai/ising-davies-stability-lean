import Criterion52
import Good31Torus
import ExactZero

/-!
# The normalized update tables for a fixed dimension

All continuity assertions are for finite comparison tori, including tables
at the boundary of the cube. Only actual parameters use the field reversal.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

abbrev Table53 (d : ℕ) := Fin (2*d+1) → ℝ

def table53 (d : ℕ) (k h : ℝ) : Table53 d :=
  fun j => isingProb 1 (h + 2*k*((j.val : ℝ)-d))

def tableClosure53 (d : ℕ) (F : Set Model) : Set (Table53 d) :=
  closure ((fun z : ℝ × ℝ => table53 d z.1 z.2) '' imageKH F)

theorem table53_continuous (d : ℕ) :
    Continuous (fun z : ℝ × ℝ => table53 d z.1 z.2) := by
  apply continuous_pi
  intro j
  let a := fun z : ℝ × ℝ => -(1:ℝ) * (2 * (z.2 + 2*z.1*((j.val : ℝ)-d)))
  have hc : Continuous a := by unfold a; fun_prop
  have hu : ∀ z, 1 + Real.exp (a z) ≠ 0 :=
    fun z => (add_pos zero_lt_one (Real.exp_pos (a z))).ne'
  exact ((continuous_const (y := (1:ℝ))).add (Real.continuous_exp.comp hc)).inv₀ hu

theorem table53_mono (d : ℕ) {k : ℝ} (hk : 0 ≤ k) (h : ℝ) :
    Monotone (table53 d k h) := by
  intro i j hij
  have hv : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show i.val ≤ j.val from hij)
  exact isingProb_mono zero_le_one (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub hv le_rfl) (by positivity)) _)

theorem table53_mem_closure {d : ℕ} {F : Set Model} {k h : ℝ}
    (hz : (k,h) ∈ closure (imageKH F)) : table53 d k h ∈ tableClosure53 d F :=
  image_closure_subset_closure_image (table53_continuous d) ⟨(k,h),hz,rfl⟩

theorem tableClosure53_cube (d : ℕ) (F : Set Model) :
    tableClosure53 d F ⊆ Set.Icc 0 1 := by
  refine closure_minimal ?_ isClosed_Icc
  rintro _ ⟨z,_,rfl⟩
  exact ⟨fun j => (isingProb_mem _ _).1, fun j => (isingProb_mem _ _).2⟩

theorem tableClosure53_compact (d : ℕ) (F : Set Model) :
    IsCompact (tableClosure53 d F) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tableClosure53_cube d F)

theorem tableClosure53_mono {d : ℕ} {F : Set Model} {p : Table53 d}
    (hp : p ∈ tableClosure53 d F) : Monotone p := by
  have hs : tableClosure53 d F ⊆ {q | Monotone q} := by
    refine closure_minimal ?_ isClosed_monotone
    rintro _ ⟨_,⟨m,_,rfl⟩,rfl⟩
    exact table53_mono d (mul_nonneg m.hb m.hJ.le) (H m)
  exact hs hp

/-- The plus count is an index even for the smallest torus side. -/
def plusIndex53 {d b : ℕ} (hb : 3 ≤ b) (i : TorusSite d b)
    (σ : Spin (TorusSite d b)) : Fin (2*d+1) :=
  ⟨((torusNbr i).filter (fun j => σ j)).card, Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans (torusNbr_card hb i).le)⟩

def tableRule53 {d b : ℕ} (hb : 3 ≤ b) (p : Table53 d)
    (i : TorusSite d b) (σ : Spin (TorusSite d b)) : ℝ :=
  p (plusIndex53 hb i σ)

theorem plusIndex53_sum {d b : ℕ} (hb : 3 ≤ b) (i : TorusSite d b)
    (σ : Spin (TorusSite d b)) :
    (∑ j ∈ torusNbr i, spinSign (σ j)) = 2 * (((plusIndex53 hb i σ).val : ℝ) - d) := by
  have hs (j : TorusSite d b) :
      spinSign (σ j) = (if σ j then (2:ℝ) else 0) - 1 := by
    cases σ j <;> norm_num [spinSign]
  simp only [hs, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, torusNbr_card hb, Nat.cast_mul, Nat.cast_ofNat, plusIndex53]
  ring

theorem tableRule53_params {d b : ℕ} (hb : 3 ≤ b) (J h β : ℝ) :
    tableRule53 hb (table53 d (β*J) (β*h)) = torusProb J h β := by
  funext i σ
  unfold tableRule53 table53 torusProb graphField isingProb isingRate
  rw [plusIndex53_sum hb]
  congr 3
  ring

def tableGap53 (d b : ℕ) (hb : 3 ≤ b) (T : ℝ) (p : Table53 d) : ℝ :=
  heatGap (tableRule53 hb p) T (fun _ : Fin d => (⟨0,by omega⟩ : Fin b))

def tableTest53 (d R : ℕ) (κ M T : ℝ) (p : Table53 d) : ℝ :=
  boxVol d R * (tableGap53 d (2*R+3) (by omega) T p +
    6 * Real.exp (-T) + 2 * Real.exp (-commonRate κ M * T))

theorem tableGap53_continuous (d b : ℕ) (hb : 3 ≤ b) (T : ℝ) :
    Continuous (tableGap53 d b hb T) := by
  have hc : Continuous (tableRule53 (d := d) hb) :=
    continuous_pi fun i => continuous_pi fun σ => continuous_apply (plusIndex53 hb i σ)
  exact (heat_gap_continuous T (fun _ : Fin d => (⟨0,by omega⟩ : Fin b))).comp hc

theorem tableTest53_continuous (d R : ℕ) (κ M T : ℝ) :
    Continuous (tableTest53 d R κ M T) :=
  continuous_const.mul (((tableGap53_continuous d (2*R+3) (by omega) T).add
    continuous_const).add continuous_const)

theorem tableTest53_open (d R : ℕ) (κ M T : ℝ) :
    IsOpen {p | tableTest53 d R κ M T p < 1/4} :=
  isOpen_lt (tableTest53_continuous d R κ M T) continuous_const

theorem tableTest53_params (d R : ℕ) (κ M T J h β : ℝ) :
    tableTest53 d R κ M T (table53 d (β*J) (β*h)) =
      boxVol d R * (uTorus d (2*R+3) (by omega) J h β T +
        6 * Real.exp (-T) + 2 * Real.exp (-commonRate κ M * T)) := by
  unfold tableTest53 tableGap53 uTorus
  rw [tableRule53_params]

theorem tableTest53_actual (d R : ℕ) (κ M T : ℝ) (m : Model) :
    tableTest53 d R κ M T (table53 d (K m) (H m)) = familyTest52 d R κ M T m := by
  rw [familyTest52_abs]
  exact tableTest53_params d R κ M T m.J |m.h| m.β

theorem tableTest53_zero (d R : ℕ) (κ M T h : ℝ) :
    tableTest53 d R κ M T (table53 d 0 h) =
      boxVol d R * (uTorus d (2*R+3) (by omega) 0 h 1 T +
        6 * Real.exp (-T) + 2 * Real.exp (-commonRate κ M * T)) := by
  simpa only [one_mul] using tableTest53_params d R κ M T 0 h 1

end
end IsingStability.Stopped.Family48

/-!
# Strict tests on the prescribed comparison side

The thermodynamic tail is estimated at the exact side 2R+3. No change
of comparison side or of the common dephasing rate is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open Filter Topology
noncomputable section

def physicalTest53 (d R : ℕ) (κ M T J h β : ℝ) : ℝ :=
  boxVol d R * (uTorus d (2*R+3) (by omega) J h β T + 6 * Real.exp (-T) +
    2 * Real.exp (-commonRate κ M * T))

variable {d : ℕ} {κ : ℝ}

/-- The prescribed comparison radius bounds the classical tail by exp(-T). -/
theorem physical_tail53 (hd : 0 < d) (hk : 0 ≤ κ) (B : ℝ) (hB : 0 < B)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) :
    let R := originalSlope d κ B * T
    |uTorus d (2*R+3) (by omega) J h β T - uInfinity d J h β T| ≤
      Real.exp (-(1:ℝ) * T) := by
  intro R
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hr : (R:ℝ) = (originalSlope d κ B : ℝ) * T := Nat.cast_mul _ _
  have hR := (original_radius d R κ B T hd hk hB.le ht hr).1
  have hh : 8 * Real.exp 1 * d + 2 ≤ (originalSlope d κ B : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hs : thermoSlope d 1 ≤ (originalSlope d κ B : ℝ) := by
    unfold thermoSlope
    linarith only [hh, show 0 ≤ (d:ℝ) * Real.exp 1 by positivity]
  have hl := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg T)
  exact (uInfinity_theta (torus_pair_comparison hd J h β hJ hβ) T
    (Nat.cast_nonneg _) R (by omega) _ le_rfl).trans
      (thermo_tail 1 T (Nat.cast_nonneg _) (hl.trans hr.ge))

/-- The time can depend on the limiting parameters. -/
theorem strict_of_gap53 (hd : 0 < d) (hk : 0 ≤ κ) (M : ℝ) (B : ℝ) (hB : 0 < B)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hg : GapRelaxation (uInfinity d J h β)) :
    ∃ T : ℕ, 1 ≤ T ∧ physicalTest53 d (originalSlope d κ B * T) κ M T J h β < 1/4 := by
  obtain ⟨C,c,_,hc,he⟩ := hg
  let s := originalSlope d κ B
  let f := fun n : ℕ => C * Real.exp (-c*n) + Real.exp (-(1:ℝ) * n)
  have hf : Tendsto (fun n => boxVol d (s*n) * f n) atTop (𝓝 0) := by
    simpa only [f, mul_add, mul_left_comm C, mul_zero, add_zero] using
      ((exp_box_decay d s c hc).const_mul C).add (exp_box_decay d s 1 zero_lt_one)
  have hl := comparison_majorant_zero d s _ (commonRate_pos hk M) f hf
  obtain ⟨T,ht,hu⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  have hb := (abs_le.mp (physical_tail53 hd hk B hB J h β hJ hβ T ht)).2
  have hv : uTorus d (2*(s*T)+3) (by omega) J h β T ≤ f T := by
    unfold f s
    linarith only [hb, he T (Nat.cast_nonneg _)]
  exact ⟨T,ht,(comparison_majorant_mono d s _ T hv).trans_lt hu⟩

/-- A spatially constant reset bias contributes no contrast. -/
theorem contrast_const53 {V : Type} [Fintype V] [DecidableEq V]
    (p : V → Spin V → ℝ) (a t : ℝ) :
    spinContrast p t (fun _ => a) = 0 := by
  have hq : heatQ p (fun _ => a) = 0 := by
    funext x
    rw [heatQ_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [weigh, smul_eq_mul]
    ring
  have hd (s : ℝ) : HasDerivAt (fun u => spinContrast p u (fun _ => a)) 0 s := by
    apply (spinContrast_deriv p (fun _ => a) s).congr_deriv
    rw [hq, map_zero]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  apply he.trans
  change (evolveAt (heatQ p) 0 (fun _ => a) (fun _ => true) -
    evolveAt (heatQ p) 0 (fun _ => a) (fun _ => false)) / 2 = 0
  rw [evolveAt_zero, sub_self, zero_div]

/-- Zero interaction, including a nonzero finite field. -/
theorem uTorus_zero53 (d b : ℕ) (hb : 3 ≤ b) (H t : ℝ) :
    uTorus d b hb 0 H 1 t = Real.exp (-t) := by
  rw [show -t = -(1:ℝ)*t by ring]
  refine spin_rate_solution _ _ (uTorus_zero _ _ hb _ _ _) ?_ t
  intro s
  let i : TorusSite d b := fun _ => ⟨0, by omega⟩
  have hq : heatQ (torusProb 0 H 1) (spinObs i) =
      (fun _ => 2 * isingProb 1 H - 1) - spinObs i := by
    funext σ
    rw [heatQ_spin, torusProb, graphField, zero_mul, zero_add, Pi.sub_apply]
  apply (spinContrast_deriv (torusProb 0 H 1) (spinObs i) s).congr_deriv
  rw [hq, map_sub, contrast_const53, zero_sub, neg_one_mul]
  rfl

theorem strict_zero53 (hd : 0 < d) (hk : 0 ≤ κ) (M B : ℝ) (hB : 0 < B) (H : ℝ) :
    ∃ T : ℕ, 1 ≤ T ∧ physicalTest53 d (originalSlope d κ B * T) κ M T 0 H 1 < 1/4 := by
  refine strict_of_gap53 hd hk M B hB 0 H 1 le_rfl zero_le_one
    ⟨1,1,one_pos,one_pos,fun t ht => ?_⟩
  rw [one_mul, neg_one_mul]
  exact (uInfinity_of_constant_sides hd 0 H 1 le_rfl zero_le_one t ht _
    (fun b hb => uTorus_zero53 d b hb H t)).le

end
end IsingStability.Stopped.Family48

/-!
# Finite parameter limits

The critical value is kept in the extended nonnegative reals. For a
positive limiting interaction k we use J = 1, β = k, h = H / k.
For k = 0 we work directly with the constant classical rule.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open Susc.Free.SL Filter Topology

variable {d : ℕ} {κ M k h : ℝ} {F : Set Model}

theorem table53_first (d : ℕ) (m : Model) :
    table53 d (K m) (H m) 0 = resetFloor (deficit d m) := by
  unfold table53 isingProb isingRate resetFloor deficit
  simp only [Fin.val_zero, Nat.cast_zero]
  congr 3
  ring

/-- The common floor passes to the closed set of update tables. -/
theorem tableClosure53_floor (hu : UniformDephasing d κ F M) :
    ∀ p ∈ tableClosure53 d F, resetFloor M ≤ p 0 := by
  have hs : tableClosure53 d F ⊆ {p : Table53 d | resetFloor M ≤ p 0} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_apply _))
    rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
    change resetFloor M ≤ table53 d (K m) (H m) 0
    rw [table53_first]
    exact hu.reset m hm
  exact fun _ hp => hs hp

theorem finite_nonneg53 (hz : (k,h) ∈ closure (imageKH F)) : 0 ≤ k ∧ 0 ≤ h := by
  have hh : imageKH F ⊆ {z : ℝ × ℝ | 0 ≤ z.1} ∩ {z | 0 ≤ z.2} := by
    rintro _ ⟨m,_,rfl⟩
    exact ⟨mul_nonneg m.hb m.hJ.le, mul_nonneg m.hb (abs_nonneg m.h)⟩
  exact closure_minimal hh ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)) hz

/-- A finite point with zero field is strictly subcritical, including in dimension one.
For nonzero field there is no restriction from the critical value. -/
theorem positive_gap53 (hd : 0 < d) (ha : Avoids (criticalBeta d 1) F)
    (hz : (k,h) ∈ closure (imageKH F)) (hk : 0 < k) :
    GapRelaxation (uInfinity d 1 (h/k) k) := by
  apply (Good.split_torus (h := h/k) hd (J := 1) zero_lt_one hk.le (le_refl (0:ℝ))).1.mp
  by_cases h0 : h = 0
  · subst h
    exact Or.inl (ha k hz)
  · exact Or.inr (div_ne_zero h0 hk.ne')

theorem finite_strict53 (hd : 0 < d) (hκ : 0 ≤ κ) (M B : ℝ) (hB : 0 < B)
    (ha : Avoids (criticalBeta d 1) F) (hz : (k,h) ∈ closure (imageKH F)) :
    ∃ T : ℕ, 1 ≤ T ∧
      tableTest53 d (originalSlope d κ B * T) κ M T (table53 d k h) < 1/4 := by
  rcases (finite_nonneg53 hz).1.eq_or_lt with hzero|hk
  · subst k
    obtain ⟨T,ht,hpass⟩ := strict_zero53 hd hκ M B hB h
    refine ⟨T,ht,?_⟩
    rw [tableTest53_zero]
    exact hpass
  · obtain ⟨T,ht,hpass⟩ := strict_of_gap53 hd hκ M B hB 1 (h/k) k zero_le_one hk.le
      (positive_gap53 hd ha hz hk)
    have he := tableTest53_params d (originalSlope d κ B * T) κ M T 1 (h/k) k
    rw [mul_one, mul_div_cancel₀ h hk.ne'] at he
    refine ⟨T,ht,?_⟩
    rw [he]
    exact hpass

/-- Every finite parameter limit has a strict integer test. The model
bound precedes the budget, and the time can depend on the limiting pair. -/
theorem finite_family53 (hd : 0 < d) (hκ : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F) :
    ∃ M : ℝ, UniformDephasing d κ F M ∧ IsCompact (tableClosure53 d F) ∧
      (∀ p ∈ tableClosure53 d F, p ∈ Set.Icc (0 : Table53 d) 1 ∧
        Monotone p ∧ resetFloor M ≤ p 0) ∧
      ∀ B : ℝ, 0 < B → ∀ k h : ℝ, (k,h) ∈ closure (imageKH F) →
        table53 d k h ∈ tableClosure53 d F ∧
        ∃ T : ℕ, 1 ≤ T ∧
          tableTest53 d (originalSlope d κ B * T) κ M T (table53 d k h) < 1/4 := by
  obtain ⟨M,hu⟩ := uniform_dephasing hκ ha.2
  exact ⟨M,hu,tableClosure53_compact d F,
    fun p hp => ⟨tableClosure53_cube d F hp,tableClosure53_mono hp,tableClosure53_floor hu p hp⟩,
    fun B hB _ _ hz => ⟨table53_mem_closure hz,finite_strict53 hd hκ M B hB ha.1 hz⟩⟩

/-- A finite limit of actual parameters identifies the limiting table.
The same test works for all sufficiently late members of that sequence. -/
theorem finite_sequence53 (hd : 0 < d) (hκ : 0 ≤ κ) (M B : ℝ) (hB : 0 < B)
    (ha : Region d (criticalBeta d 1) F) (a : ℕ → Model) (haF : ∀ n, a n ∈ F)
    (hz : Tendsto (fun n => (K (a n), H (a n))) atTop (𝓝 (k,h)))
    {p : Table53 d} (hp : Tendsto (fun n => table53 d (K (a n)) (H (a n))) atTop (𝓝 p)) :
    p = table53 d k h ∧ ∃ T : ℕ, 1 ≤ T ∧
      tableTest53 d (originalSlope d κ B * T) κ M T p < 1/4 ∧
      ∀ᶠ n in atTop, familyTest52 d (originalSlope d κ B * T) κ M T (a n) < 1/4 := by
  have hm : (k,h) ∈ closure (imageKH F) :=
    isClosed_closure.mem_of_tendsto hz (Eventually.of_forall fun n =>
      subset_closure (show (K (a n), H (a n)) ∈ imageKH F from ⟨a n,haF n,rfl⟩))
  have hc := ((table53_continuous d).tendsto (k,h)).comp hz
  simp only [Function.comp_def] at hc
  have he : p = table53 d k h := tendsto_nhds_unique hp hc
  obtain ⟨T,ht,hpass⟩ := finite_strict53 hd hκ M B hB ha.1 hm
  rw [← he] at hpass
  refine ⟨he,T,ht,hpass,?_⟩
  have ho := tableTest53_open d (originalSlope d κ B * T) κ M T
  have hevent : ∀ᶠ n in atTop, tableTest53 d (originalSlope d κ B * T) κ M T
      (table53 d (K (a n)) (H (a n))) < 1/4 :=
    hp (ho.mem_nhds (show p ∈ {q | tableTest53 d (originalSlope d κ B * T) κ M T q < 1/4}
      from hpass))
  filter_upwards [hevent] with n hn
  rw [← tableTest53_actual]
  exact hn

end
end IsingStability.Stopped.Family48
