import Censor31Osc
import RestrictedFlow

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

open Filter Topology
variable {d L : ℕ} (hl : 3 ≤ L) (J h β : ℝ) (I : Finset (TorusSite d L))

theorem kernel_step (τ : Spin (TorusSite d L)) (t : ℝ) (f : Spin ↥I → ℝ) (x : Spin ↥I) :
    evolveAt (heatQ (frozenProb J h β I τ)) t f x =
      ∑ z, frozenKernel J h β I τ 1 x z *
        evolveAt (heatQ (frozenProb J h β I τ)) (t-1) f z := by
  rw [← frozenKernel_test]
  unfold evolveAt
  rw [← mul_apply_eq_comp, ← EntryFlow.exp_add (heatQ (frozenProb J h β I τ)) 1 (t-1),
    show (1:ℝ)+(t-1) = t by ring]

theorem oscillation {c : ℝ} (hc : ∀ τ x, c ≤ frozenKernel J h β I τ 1 x (fun _ => true))
    (τ : Spin (TorusSite d L)) (f : Spin ↥I → ℝ) (hf : ∀ x, f x ∈ Set.Icc (-1:ℝ) 1)
    (n : ℕ) (t : ℝ) (ht : (n:ℝ) ≤ t) (x y : Spin ↥I) :
    evolveAt (heatQ (frozenProb J h β I τ)) t f x -
      evolveAt (heatQ (frozenProb J h β I τ)) t f y ≤ (1-c)^n * 2 := by
  induction n generalizing t x y with
  | zero =>
    rw [Nat.cast_zero] at ht
    have hq := heat_observable_bounds _ (frozenProb_mem J h β I τ) t ht _ _ f hf
    rw [pow_zero, one_mul]
    linarith only [(hq x).2,(hq y).1]
  | succ n ih =>
    rw [kernel_step J h β I τ t f x,kernel_step J h β I τ t f y,pow_succ',mul_assoc]
    exact contract _ _ (fun z => (frozenKernel_mem _ _ _ _ _ _ zero_le_one x z).1)
      (frozenKernel_sum _ _ _ _ _ _ zero_le_one x)
      (fun z => (frozenKernel_mem _ _ _ _ _ _ zero_le_one y z).1)
      (frozenKernel_sum _ _ _ _ _ _ zero_le_one y)
      (fun _ => true) (hc τ x) (hc τ y) (ih (t-1) (by push_cast at ht; linarith only [ht]))

include hl
theorem reset_bound :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ τ (f : Spin ↥I → ℝ),
      (∀ x, f x ∈ Set.Icc (-1:ℝ) 1) → ∀ (n : ℕ) (t : ℝ), (n:ℝ) ≤ t → ∀ x,
        |evolveAt (heatQ (frozenProb J h β I τ)) t f x -
          ∑ y, frozenGibbs J h β I τ y * f y| ≤ (1-c)^n * 2 := by
  obtain ⟨c,hc,h1,hh⟩ := atom_bound J h β I hl
  refine ⟨c,hc,h1, fun τ f hf n t ht x => ?_⟩
  let g := evolveAt (heatQ (frozenProb J h β I τ)) t f
  have he : g x - (∑ y, frozenGibbs J h β I τ y * f y) =
      ∑ y, frozenGibbs J h β I τ y * (g x - g y) := by
    rw [← frozenGibbs_stationary hl J h β I τ t f]
    simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, frozenGibbs_sum, one_mul,g]
  rw [show evolveAt (heatQ (frozenProb J h β I τ)) t f = g from rfl,he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ho := oscillation J h β I hh τ f hf n t ht
  calc
    _ ≤ ∑ y, frozenGibbs J h β I τ y * ((1-c)^n * 2) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (frozenGibbs_nonneg _ _ _ _ _ _)]
      apply mul_le_mul_of_nonneg_left _ (frozenGibbs_nonneg _ _ _ _ _ _)
      exact abs_sub_le_iff.mpr ⟨ho x y,ho y x⟩
    _ = _ := by rw [← Finset.sum_mul,frozenGibbs_sum,one_mul]

theorem reset_limit (i : ↥I) (b : Bool) :
    Tendsto (fun t => evolveAt (heatQ (frozenProb J h β I (fun _ => b))) t
      (spinObs i) (fun _ => b)) atTop (𝓝 (thinMean J h β I (fun _ => b) i)) := by
  obtain ⟨c,hc,h1,hh⟩ := reset_bound hl J h β I
  have hs (x : Spin ↥I) : spinObs i x ∈ Set.Icc (-1:ℝ) 1 := by
    unfold spinObs
    cases x i <;> norm_num [spinSign]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h1)
    (sub_lt_self _ hc)).eventually (gt_mem_nhds (half_pos hε))).exists
  have hu : (1-c)^n * 2 < ε := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hn
  refine ⟨n, fun t ht => ?_⟩
  rw [Real.dist_eq]
  exact (hh (fun _ => b) (spinObs i) hs n t ht (fun _ => b)).trans_lt hu

end
end IsingStability.Stopped.Censor

