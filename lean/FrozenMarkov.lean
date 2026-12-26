import FrozenBoundary
import ComparisonLaw

/-!
# Stochasticity and uniqueness of equilibrium in the frozen region

Bound the heat kernel by finite marked words without any attractiveness
assumption. For uniqueness, the squared differences of a stationary
density along single flips sum to zero with strictly positive weights.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

theorem heat_observable_bounds {V : Type} [Fintype V] [DecidableEq V]
    (p : V → Spin V → ℝ) (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) (a b : ℝ) (f : Spin V → ℝ)
    (hf : ∀ y, f y ∈ Set.Icc a b) (x : Spin V) :
    evolveAt (heatQ p) t f x ∈ Set.Icc a b := by
  let s := heatThresholds p
  have hs := heatThresholds_bounds p hp
  have h1 := heatThresholds_one p
  have hm := heatThresholds_mem p
  have hc : Continuous (fun A : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) => A f x) :=
    (continuous_apply x).comp (continuous_id.clm_apply continuous_const)
  apply isClosed_Icc.mem_of_tendsto (hc.continuousAt.tendsto.comp (euler_limit (heatQ p) t ht))
  filter_upwards [eventual_word_law V s hs h1 t ht] with n hn
  simp only [Function.comp_apply, ← heatRun_mean p s hs h1 hm, smul_eq_mul]
  let w := wordMass (n := n) (tossMass V s (t/n))
  have he (z : ℝ) : ∑ v, w v * z = z := by
    rw [← Finset.sum_mul,show ∑ v, w v = 1 from hn.2.2.2, one_mul]
  exact ⟨(he a).symm.le.trans (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hf _).1 (hn.2.2.1 v)),
    le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf _).2 (hn.2.2.1 v))
      (he b).le⟩

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem frozenKernel_mem (t : ℝ) (ht : 0 ≤ t) (x y : Spin ↥I) :
    frozenKernel J h β I τ t x y ∈ Set.Icc (0:ℝ) 1 := by
  apply heat_observable_bounds _ (frozenProb_mem J h β I τ) t ht
  intro z
  by_cases hz : z = y <;> simp [hz]

theorem frozenKernel_sum (t : ℝ) (ht : 0 ≤ t) (x : Spin ↥I) :
    ∑ y, frozenKernel J h β I τ t x y = 1 := by
  have he := heat_observable_bounds _ (frozenProb_mem J h β I τ) t ht 1 1 (fun _ => 1)
    (fun _ => ⟨le_rfl,le_rfl⟩) x
  rw [frozenKernel_test] at he
  simpa only [mul_one] using le_antisymm he.2 he.1

theorem frozenKernel_add (s t : ℝ) (x y : Spin ↥I) :
    frozenKernel J h β I τ (s+t) x y =
      ∑ z, frozenKernel J h β I τ s x z * frozenKernel J h β I τ t z y := by
  have he := frozenKernel_test J h β I τ s
    (evolveAt (heatQ (frozenProb J h β I τ)) t (Pi.single y 1)) x
  unfold frozenKernel evolveAt at *
  rw [EntryFlow.exp_add (heatQ (frozenProb J h β I τ)) s t, mul_apply_eq_comp]
  exact he

theorem frozenKernel_gibbs (hl : 3 ≤ L) (t : ℝ) (y : Spin ↥I) :
    ∑ x, frozenGibbs J h β I τ x * frozenKernel J h β I τ t x y = frozenGibbs J h β I τ y := by
  have he := frozenGibbs_stationary hl J h β I τ t (Pi.single y 1)
  simpa [frozenKernel, Pi.single_apply] using he

theorem frozen_square_identity (f : Spin ↥I → ℝ) (x : Spin ↥I) :
    heatQ (frozenProb J h β I τ) (fun z => f z ^ 2) x -
      2 * f x * heatQ (frozenProb J h β I τ) f x =
      ∑ i, frozenRate J h β I τ i x * (f (fullFlip i x) - f x)^2 := by
  rw [frozen_heatQ_apply, frozen_heatQ_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem frozenGibbs_unique_generator (hl : 3 ≤ L) (ρ : Spin ↥I → ℝ)
    (hn : ∑ x, ρ x = 1) (hs : ∀ f, ∑ x, ρ x * heatQ (frozenProb J h β I τ) f x = 0) :
    ρ = frozenGibbs J h β I τ := by
  let π := frozenGibbs J h β I τ
  let f := fun x => ρ x / π x
  let Q := heatQ (frozenProb J h β I τ)
  let D := fun x i => frozenRate J h β I τ i x * (f (fullFlip i x) - f x)^2
  have hp (x) : 0 < π x := frozenGibbs_pos _ _ _ _ _ _
  have he (x) : π x * f x = ρ x := mul_div_cancel₀ _ (hp x).ne'
  have hd (x i) : 0 ≤ D x i := mul_nonneg (isingRate_pos _ _).le (sq_nonneg _)
  have hz : (∑ x, π x * ∑ i, D x i) = 0 := by
    have hD (x) : π x * ∑ i, D x i = π x * Q (fun z => f z ^ 2) x - 2 * (ρ x * Q f x) := by
      unfold D Q
      rw [← frozen_square_identity, ← he x]
      ring
    simp only [hD, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ x, π x * Q (fun z => f z ^ 2) x = 0 from frozenGibbs_generator J h β I τ hl (fun z => f z ^ 2),
      show ∑ x, ρ x * Q f x = 0 from hs f, mul_zero, sub_zero]
  have hflip (i x) : f (fullFlip i x) = f x := by
    have hn' (z) : 0 ≤ ∑ i, D z i := Finset.sum_nonneg fun j _ => hd z j
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (hp z).le (hn' z))).mp hz x (Finset.mem_univ _)
    have hx' := (mul_eq_zero.mp hx).resolve_left (hp x).ne'
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hd x j)).mp hx' i (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hi).resolve_left (isingRate_pos _ _).ne'))
  funext x
  have hc : (∑ z, ρ z) = (∑ z, π z) * f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by rw [spin_flip_const f hflip x z, he]
  rw [hn,show ∑ z, π z = 1 from frozenGibbs_sum _ _ _ _ _,one_mul] at hc
  exact (he x).symm.trans (by rw [← hc,mul_one])

theorem frozenGibbs_unique (hl : 3 ≤ L) (ρ : Spin ↥I → ℝ)
    (hn : ∑ x, ρ x = 1)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ f,
      ∑ x, ρ x * evolveAt (heatQ (frozenProb J h β I τ)) t f x = ∑ x, ρ x * f x) :
    ρ = frozenGibbs J h β I τ := by
  apply frozenGibbs_unique_generator J h β I τ hl ρ hn
  intro f
  let Q := heatQ (frozenProb J h β I τ)
  let F (t : ℝ) := ∑ x, ρ x * evolveAt Q t f x
  have he (x : Spin ↥I) :
      HasDerivAt (fun u => evolveAt Q u f x) (Q (evolveAt Q 0 f) x) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin ↥I => ℝ) x).hasFDerivAt.comp_hasDerivAt
      0 (evolveAt_deriv Q 0 f)
  have hd : HasDerivWithinAt F (∑ x, ρ x * Q f x) (Set.Ici 0) 0 := by
    have hv := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => (he x).const_mul (ρ x))
    rw [evolveAt_zero] at hv
    exact hv.hasDerivWithinAt
  have hc : HasDerivWithinAt F 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (∑ x, ρ x * f x)).congr_of_mem
      (fun t ht => hs t ht f) Set.self_mem_Ici
  exact (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici 0))

end
end IsingStability.Stopped

