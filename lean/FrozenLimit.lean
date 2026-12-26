import RegionBasis


/-! # Convergence for every frozen exterior, also for an empty interior -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {d L : ℕ} (hl : 3 ≤ L) (J h β : ℝ) (I : Finset (TorusSite d L))
  (τ : Spin (TorusSite d L))
include hl

theorem frozenKernel_pos (t : ℝ) (ht : 0 < t) (x y : Spin ↥I) :
    0 < frozenKernel J h β I τ t x y := by
  let Q := heatQ (frozenProb J h β I τ)
  let f (u : Spin ↥I) := frozenKernel J h β I τ t u y
  have hn (z) : 0 ≤ f z := (frozenKernel_mem J h β I τ t ht.le z y).1
  have hzero (i : ↥I) (z) (hz : f z = 0) : f (fullFlip i z) = 0 := by
    have hd : HasDerivAt (fun s => frozenKernel J h β I τ s z y) (Q f z) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin ↥I => ℝ) z).hasFDerivAt.comp_hasDerivAt
        t (evolveAt_deriv Q t (Pi.single y 1))
    have hg : Q f z ≤ 0 := by
      apply le_of_tendsto hd.tendsto_slope_zero_left
      filter_upwards [eventually_mem_nhdsWithin,
        (lt_mem_nhds (neg_lt_zero.mpr ht)).filter_mono nhdsWithin_le_nhds] with r hr hr'
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt (show r < 0 from hr)))
        (sub_nonneg.mpr (hz.le.trans (frozenKernel_mem J h β I τ _ (by linarith only [hr']) z y).1))
    unfold Q at hg
    rw [frozen_heatQ_apply, hz] at hg
    simp only [sub_zero] at hg
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (show 0 ≤ frozenRate J h β I τ j z from (isingRate_pos _ _).le)
        (hn (fullFlip j z)) )).mp (le_antisymm hg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (isingRate_pos _ _).le (hn _))) i (Finset.mem_univ _)
    exact (mul_eq_zero.mp h1).resolve_left (isingRate_pos _ _).ne'
  have hiff (i : ↥I) (z) : f (fullFlip i z) = 0 ↔ f z = 0 :=
    ⟨fun he => by simpa only [fullFlip_involutive i z] using hzero i _ he,hzero i z⟩
  by_contra! hx
  have he : f x = 0 := le_antisymm hx (hn x)
  have hf (z) : f z = 0 := by
    have hh := spin_flip_const (fun a => if f a = 0 then 1 else 0)
      (fun i a => by simp only [hiff]) x z
    by_contra h'
    simp [he,h'] at hh
  have hg := frozenKernel_gibbs J h β I τ hl t y
  change ∑ z, frozenGibbs J h β I τ z * f z = _ at hg
  simp only [hf,mul_zero,Finset.sum_const_zero] at hg
  exact (frozenGibbs_pos J h β I τ y).ne hg

theorem frozen_minorization :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x y,
    c * frozenGibbs J h β I τ y ≤ frozenKernel J h β I τ 1 x y := by
  let f := fun z : Spin ↥I × Spin ↥I => frozenKernel J h β I τ 1 z.1 z.2
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f z,frozenKernel_pos hl J h β I τ 1 zero_lt_one _ _,
    (frozenKernel_mem J h β I τ 1 zero_le_one _ _).2,fun x y => ?_⟩
  have hg : frozenGibbs J h β I τ y ≤ 1 := by
    rw [← frozenGibbs_sum J h β I τ]
    exact Finset.single_le_sum (fun j _ => (frozenGibbs_pos J h β I τ j).le) (Finset.mem_univ y)
  exact (mul_le_of_le_one_right (frozenKernel_pos hl J h β I τ 1 zero_lt_one _ _).le hg).trans
    (hz (x,y) (Finset.mem_univ _))

theorem frozenKernel_limit (x y : Spin ↥I) :
    Tendsto (fun t => frozenKernel J h β I τ t x y) atTop (𝓝 (frozenGibbs J h β I τ y)) := by
  obtain ⟨c,hc,hc1,hm⟩ := frozen_minorization hl J h β I τ
  let p := frozenGibbs J h β I τ
  let K := frozenKernel J h β I τ
  have hpow (n : ℕ) (t : ℝ) (ht : n ≤ t) (u : Spin ↥I) : |K t u y - p y| ≤ (1-c)^n := by
    induction n generalizing t u with
    | zero =>
      simp only [Nat.cast_zero] at ht
      have hpy : p y ≤ 1 := by
        rw [← frozenGibbs_sum J h β I τ]
        exact Finset.single_le_sum (fun j _ => (frozenGibbs_pos J h β I τ j).le) (Finset.mem_univ y)
      have hk : K t u y ∈ Set.Icc (0:ℝ) 1 := frozenKernel_mem J h β I τ t ht u y
      have hp : 0 < p y := frozenGibbs_pos J h β I τ y
      rw [pow_zero, abs_le]
      constructor <;> linarith [hk.1,hk.2]
    | succ n ih =>
      let w := fun z => K 1 u z - c * p z
      have hw (z) : 0 ≤ w z := sub_nonneg.mpr (hm u z)
      have hs : ∑ z, w z = 1 - c := by
        simp only [w,K,p,Finset.sum_sub_distrib,← Finset.mul_sum,frozenGibbs_sum,
          frozenKernel_sum J h β I τ 1 zero_le_one,mul_one]
      have he : K t u y - p y = ∑ z, w z * (K (t-1) z y - p y) := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs]
        simp only [w,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,K,p,
          ← frozenKernel_add,frozenKernel_gibbs J h β I τ hl,show 1 + (t-1) = t by ring]
        ring
      rw [he,pow_succ',← hs,Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul,abs_of_nonneg (hw z),hs]
      exact mul_le_mul_of_nonneg_left (ih (t-1) (by push_cast at ht; linarith) z) (hw z)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc1)
    (sub_lt_self _ hc)).eventually (gt_mem_nhds hε)).exists
  exact ⟨n,fun t ht => by rw [Real.dist_eq]; exact (hpow n t ht x).trans_lt hn⟩

theorem frozenTV_limit (x : Spin ↥I) :
    Tendsto (fun t => frozenTV J h β I τ t x) atTop (𝓝 0) := by
  have hs := tendsto_finsetSum Finset.univ fun y _ =>
    ((frozenKernel_limit hl J h β I τ x y).sub
      (tendsto_const_nhds (x := frozenGibbs J h β I τ y))).abs
  simpa [frozenTV] using hs.div_const 2

variable (A : Finset (TorusSite d L))

omit hl in
theorem frozenWorst_nonneg (t : ℝ) : 0 ≤ frozenWorst J h β A t := by
  refine le_trans ?_ (frozenTV_le_worst J h β (fun _ => false) A t (fun _ => false))
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem frozenWorst_limit : Tendsto (frozenWorst J h β A) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ ha => .of_forall fun t => ha.trans_le (frozenWorst_nonneg J h β A t),?_⟩
  intro b hb
  have hs : ∀ᶠ t : ℝ in atTop, ∀ u x, frozenTV J h β (activeSites A) u t x < b / 2 :=
    eventually_all.mpr fun u => eventually_all.mpr fun x =>
      (frozenTV_limit hl J h β _ u x).eventually (gt_mem_nhds (half_pos hb))
  exact hs.mono fun t ht =>
    (frozenWorst_le J h β A t (b/2) fun u x => (ht u x).le).trans_lt (half_lt_self hb)

end
end IsingStability.Stopped

