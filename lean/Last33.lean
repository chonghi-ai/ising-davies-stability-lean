import Line33

/-! Pay one unit for the first fixed-site witness, then use the twirl estimate. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Cover.Last
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V] {u : ℝ} {f : Block (Spin V)}

def cost (m : ℕ) : ℝ := (3*(m:ℝ)-1)/2

theorem cost_pos {m : ℕ} (hm : 0 < m) : 0 < cost m := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold cost
  linarith

theorem witness (hf : Close f u) (s : Finset V) (hs : s.Nonempty) :
    ∃ M : Block (Spin V), (∀ i ∈ s, ∀ z, spinAd i z M = M) ∧ ‖f - M‖ ≤ cost s.card * u := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      obtain ⟨M,hm,he⟩ := hf i
      refine ⟨M,by simpa using hm,?_⟩
      norm_num [cost]
      exact he
    obtain ⟨M,hm,he⟩ := ih h
    refine ⟨spinTwirl i M,?_,?_⟩
    · intro j hj z
      rcases Finset.mem_insert.mp hj with rfl|hk
      · exact spinTwirl_fix _ _ _
      · rw [spinTwirl_comm,hm j hk]
    have hn : ‖spinTwirl i f - spinTwirl i M‖ ≤ cost s.card * u := by
      rw [spinTwirl,spinTwirl,← map_sub,← map_sub]
      exact (spinHalf_norm _ _ _).trans ((spinHalf_norm _ _ _).trans he)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (spinTwirl i f) _).trans
      ((add_le_add (twirl_close i hf) hn).trans_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    unfold cost
    rw [Nat.cast_add,Nat.cast_one]
    ring

theorem scalar [Nonempty V] (hf : Close f u) :
    ∃ z : ℂ, ‖f - z • (1 : Block (Spin V))‖ ≤ cost (Fintype.card V) * u := by
  obtain ⟨M,hm,he⟩ := witness hf Finset.univ Finset.univ_nonempty
  have hx := spinAd_fixed_average (fun _ : V => True) M (fun i _ => hm i (Finset.mem_univ _))
  rw [pauliAverage_all] at hx
  exact ⟨normalizedSpinTrace M,by rw [hx]; exact he⟩

theorem supported (P : V → Prop) [DecidablePred P] (hu : 0 ≤ u) (hf : Close f u)
    (D : EndBlock (Spin V)) {r : ℕ} (hp : 0 < r)
    (hr : (Finset.univ.filter P).card ≤ r)
    (hn : ∀ M, ‖observableDual D M‖ ≤ traceSize D * ‖M‖)
    (hz : ∀ M, observableDual D (pauliAverage P M) = 0) :
    ‖observableDual D f‖ ≤ cost r * traceSize D * u := by
  have hw : ∃ M : Block (Spin V), (∀ i, P i → ∀ z, spinAd i z M = M) ∧
      ‖f-M‖ ≤ cost r * u := by
    rcases (Finset.univ.filter P).eq_empty_or_nonempty with he|he
    · refine ⟨f,fun i hi => ?_,by rw [sub_self,norm_zero]; exact mul_nonneg (cost_pos hp).le hu⟩
      have h := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
      rw [he] at h
      exact (Finset.notMem_empty i h).elim
    obtain ⟨M,hm,hd⟩ := witness hf _ he
    have ht : cost (Finset.univ.filter P).card ≤ cost r := by
      unfold cost
      gcongr
    exact ⟨M,fun i hi => hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩),
      hd.trans (mul_le_mul_of_nonneg_right ht hu)⟩
  obtain ⟨M,hm,hd⟩ := hw
  have hM := hz M
  rw [spinAd_fixed_average P M hm] at hM
  calc
    _ = ‖observableDual D (f-M)‖ := by rw [map_sub,hM,sub_zero]
    _ ≤ _ := (hn _).trans ((mul_le_mul_of_nonneg_left hd (traceSize_nonneg D)).trans_eq (by ring))

variable {A : Type} [Fintype A] {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

def load (a r : ℕ) (T S : ℝ) := T * a * cost r * S

theorem difference_bound (hrp : 0 < r) (hc : LocalCover R P D E F a r T B S) (har : a ≤ r)
    {f : Block (Spin V)} {u : ℝ} (hu : 0 ≤ u) (hf : Close f u) (j : V) :
    ‖observableDual (E j - D j) f‖ ≤ cost r * traceSize (E j - D j) * u := by
  obtain ⟨G,hg,he⟩ := hc.newSite j
  obtain ⟨H,hh,hd⟩ := hc.refSite j
  rw [he,hd]
  refine supported (R j) hu hf _ hrp ((hc.size j).trans har) ?_ ?_
  · intro M
    rw [dual_minus, LinearMap.sub_apply]
    exact dual_diff (onSupport_gkls _ hh) (onSupport_gkls _ hg) M
  · intro M
    rw [dual_minus, LinearMap.sub_apply, perturb_average_zero _ _ hg,
      perturb_average_zero _ _ hh, sub_zero]

theorem extra_bound (hrp : 0 < r) (hc : LocalCover R P D E F a r T B S)
    {f : Block (Spin V)} {u : ℝ} (hu : 0 ≤ u) (hf : Close f u) (j : A) :
    ‖observableDual (F j) f‖ ≤ cost r * traceSize (F j) * u := by
  obtain ⟨G,hg,he⟩ := hc.extra j
  rw [he]
  exact supported (P j) hu hf _ hrp (hc.locality j)
    (dual_size (observableDual_trace _ (onSupport_gkls _ hg))) (perturb_average_zero _ _ hg)

theorem one_step (hrp : 0 < r) (hc : LocalCover R P D E F a r T B S) (har : a ≤ r) (hs : 0 ≤ S)
    (ht : 0 ≤ T) {Q : V → EndBlock (Spin V)} (hq : Half D Q T)
    {u : ℝ} (hu : 0 ≤ u) (f : Block (Spin V)) (h0 : Near Q f u)
    (hf : ∀ s ∈ Set.Icc 0 T, Near Q (flowDual ((∑ j, E j) + ∑ j, F j) s f) u) :
    Near Q (flowDual ((∑ j, E j) + ∑ j, F j) T f) ((1/2+load a r T S)*u) := by
  let G := (∑ j, E j) + ∑ j, F j
  have hclose (s : ℝ) (he : s ∈ Set.Icc 0 T) : Close (flowDual G s f) u := by
    refine uniform_close ?_ (hf s he)
    intro j M hM z
    have h := (hq j).1 M z
    rwa [hM] at h
  intro i
  obtain ⟨K,hk,hcK,hk'⟩ := comparison_with hc har hs (div_nonneg (cost_pos hrp).le (Nat.cast_nonneg r)) i
  have hr : (r:ℝ) ≠ 0 := by positivity
  simp only [div_mul_cancel₀ _ hr] at hk'
  have hd := duhamel hc.target_gkls ((reference_gkls hc i).add hk) ht f
    (fun s he => hk' _ u hu (difference_bound hrp hc har hu (hclose s he))
      (extra_bound hrp hc hu (hclose s he)))
  obtain ⟨g,hg,hfg⟩ := h0 i
  let w := flowDual (D i+K) T f
  have hv := (hq i).2.2 K hk hcK f g hg
  refine ⟨observableDual (Q i) w,(hq i).2.1 w,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
  exact (add_le_add hd (hv.trans (mul_le_mul_of_nonneg_left hfg (by norm_num)))).trans_eq
    (by unfold load;field_simp;ring)

theorem tail (hrp : 0 < r) (hc : LocalCover R P D E F a r T B S) (har : a ≤ r) (hs : 0 ≤ S)
    (ht : 0 < T) {q : ℝ} (hq : 0 < q) (hm : 1/2 + load a r T S ≤ q)
    {f : Block (Spin V)} (h₁ : ‖f‖ ≤ 1) (n : ℕ) (s : ℝ) (he : (n:ℝ)*T ≤ s) :
    Close (flowDual ((∑ j, E j) + ∑ j, F j) s f) (q^n) := by
  let G := (∑ j, E j) + ∑ j, F j
  have hg : IsGKLS G := hc.target_gkls
  obtain ⟨Q,hQ⟩ := projections hc ht.le
  apply uniform_close (D := Q)
  · intro j M hj z
    have h := (hQ j).1 M z
    rwa [hj] at h
  refine window (R := fun t u => Near Q (flowDual G t f) u) ht hq.le ?_ ?_ n s he
  · intro t h
    apply initial
    rw [flowDual_eq_exp G hg]
    exact (flow_contraction G hg t h f).trans h₁
  intro t u _ hu h
  have hx := h 0 (Set.left_mem_Icc.mpr ht.le)
  rw [add_zero] at hx
  have hy (z : ℝ) (hz : z ∈ Set.Icc 0 T) : Near Q (flowDual G z (flowDual G t f)) u := by
    rw [← flowDual_add G hg,add_comm z]
    exact h z hz
  rw [add_comm t,flowDual_add G hg]
  intro i
  obtain ⟨g,hg',ha⟩ := one_step hrp hc har hs ht.le hQ hu _ hx hy i
  exact ⟨g,hg',ha.trans (mul_le_mul_of_nonneg_right hm hu)⟩

theorem pair_bound [Nonempty V] {G : EndBlock (Spin V)} (hg : IsGKLS G)
    {t u : ℝ} (hu : 0 ≤ u) (hc : ∀ f, ‖f‖ ≤ 1 → Close (flowDual G t f) u)
    (ρ σ : Block (Spin V)) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow G t ρ - EntryFlow.flow G t σ) ≤ 2 * cost (Fintype.card V) * u := by
  have hp := cost_pos (Fintype.card_pos (α := V))
  apply traceNorm_le
  intro f hf
  rw [Matrix.sub_mul,map_sub,trace_flow_dual_real G hg,trace_flow_dual_real G hg,
    ← map_sub,← Matrix.sub_mul]
  let w := flowDual G t f
  obtain ⟨z,hz⟩ := scalar (hc f hf)
  have he : matrixTrace _ ((ρ-σ) * (z • (1 : Block (Spin V)))) = 0 := by
    rw [Matrix.mul_smul,Matrix.mul_one,matrixTrace_csmul,map_sub,hρ.2,hσ.2,sub_self,smul_zero]
  have ht := traceNorm_test_opNorm (ρ-σ) (w - z • 1)
  rw [Matrix.mul_sub,map_sub,he,sub_zero] at ht
  exact ht.trans ((mul_le_mul hz (state_distance_le_two ρ σ hρ hσ)
    (traceNorm_nonneg _) (by positivity)).trans_eq (by ring))

theorem mixing [Nonempty V] (hrp : 0 < r) (hc : LocalCover R P D E F a r T B S)
    (har : a ≤ r) (hs : 0 ≤ S) (ht : 0 < T)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hm : 1/2 + load a r T S ≤ q) :
    ExponentialMixing ((∑ j, E j) + ∑ j, F j)
      (2*cost (Fintype.card V)/q) (-Real.log q/T) := by
  have hp := cost_pos (Fintype.card_pos (α := V))
  refine mixing_of_pair _ hc.target_gkls _ _
    (div_pos (neg_pos.mpr (Real.log_neg hq hq')) ht) ?_
  intro t h ρ σ hρ hσ
  have hx := sub_nonneg.mp (step_remainder T ht t h).1
  refine (pair_bound hc.target_gkls (pow_nonneg hq.le ⌊t/T⌋₊)
    (fun _ hf => tail hrp hc har hs ht hq hm hf _ t hx) ρ σ hρ hσ).trans ?_
  exact (mul_le_mul_of_nonneg_left (floor_rate ht hq hq' h) (by positivity :
    (0:ℝ) ≤ 2 * cost (Fintype.card V))).trans_eq (by ring)

theorem sharp (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : load (2*d+1) (max (2*d+1) k) (coverOptTime d) (coverBudget d J h β ε ν) < 1/2) :
    CoverMixing d k J h β ε ν := by
  let q := 1/2 + load (2*d+1) (max (2*d+1) k) (coverOptTime d) (coverBudget d J h β ε ν)
  have hn' := coverBudget_nonneg d J h β ε ν hj.le hb he hn
  have ht := coverOptTime_pos d
  have hp : 0 < max (2*d+1) k := by omega
  have hcost := cost_pos hp
  have hq : 0 < q := by unfold q load; positivity
  have hq' : q < 1 := by unfold q; linarith
  refine ⟨3/q,-Real.log q/coverOptTime d,by positivity,
    div_pos (neg_pos.mpr (Real.log_neg hq hq')) ht,?_⟩
  intro L hl A inst P K instK hK hk hw
  let _ : NeZero L := ⟨by omega⟩
  have hm := mixing hp (cover_instance P K J h β ε ν hl hb he hK hw hj hn k hk
    (coverOptTime d) ht.le ((coverOptTime_iff d _).mpr le_rfl)) (le_max_left _ _) hn' ht hq hq' le_rfl
  rw [torusSite_card] at hm
  have hN : 0 < (L^d:ℕ) := by positivity
  have hb' : 0 ≤ 2 * cost (L^d) / q := by have := cost_pos hN;positivity
  have hC : 2 * cost (L^d) / q ≤ 3/q * ((L^d:ℕ):ℝ) := by
    unfold cost
    field_simp
    linarith
  rw [familyGen,Finset.smul_sum]
  exact mixing_mono _ hb' hC le_rfl hm


theorem endpoint (hr : 0 < r) (he : Cover.load a r T S = 1/2) :
    1/2 + load a r T S = 1 - 1/(6*(r:ℝ)) ∧ load a r T S < 1/2 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hx : 1/2 + load a r T S = 1 - 1/(6*(r:ℝ)) := by
    suffices hx : (1 - (1/2 + load a r T S)) * (6*(r:ℝ)) = 1 by
      have hz := (eq_div_iff (by positivity : (6*(r:ℝ)) ≠ 0)).mpr hx
      linarith only [hz]
    unfold Cover.load at he
    unfold load cost
    linarith only [he,congrArg (fun z : ℝ => z * r) he]
  exact ⟨hx,by linarith only [hx,show (0:ℝ) < 1/(6*r) by positivity]⟩

def arg : ℝ := (72 * coverOptTime 1)⁻¹

theorem gain : arg / newArg = 9/8 := by
  have ht := coverOptTime_pos 1
  rw [arg,newArg,div_inv_eq_mul]
  field_simp
  ring

theorem arg_mem : arg ∈ Set.Ioo (0:ℝ) 1 := by
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (coverRoot_bounds 6 (by norm_num)).1
  have hp : 1 < 72 * coverOptTime 1 := by rw [time_six];linarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans hp),inv_lt_one_of_one_lt₀ hp⟩

theorem load_line (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) =
    36 * coverOptTime 1 * Real.tanh (β*(2*J+|h|)) := by
  rw [load,max_eq_left hk,coverBudget,cost]
  norm_num
  ring

theorem line_iff (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) < 1/2 ↔
      β*(2*J+|h|) < Real.artanh arg := by
  have ht := coverOptTime_pos 1
  rw [load_line k hk,← cover_tanh_lt _ _ arg_mem,arg,← one_div,
    lt_div_iff₀ (show 0 < 72 * coverOptTime 1 by positivity)]
  constructor <;> intro hlt <;> linarith

theorem line_mix (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J)
    (hb : 0 ≤ β) (hn : 0 ≤ ν) (hx : β*(2*J+|h|) < Real.artanh ((72*coverOptTime 1)⁻¹)) :
    CoverMixing 1 k J h β 0 ν :=
  sharp 1 k J h β 0 ν hj hb le_rfl hn ((line_iff k hk J h β ν).mpr hx)

theorem previous_boundary (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J)
    (hb : 0 ≤ β) (hn : 0 ≤ ν) (he : β*(2*J+|h|) = Real.artanh newArg) :
    ¬lineTest k J h β ν ∧ CoverMixing 1 k J h β 0 ν := by
  obtain ⟨h₁,h₂⟩ := line_boundary k hk J h β ν he
  exact ⟨h₂,sharp 1 k J h β 0 ν hj hb le_rfl hn (endpoint (by omega) h₁).2⟩

end
end IsingStability.Stopped.Cover.Last
