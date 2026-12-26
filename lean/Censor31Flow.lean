import Censor31Euler
import RestrictedFlow

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

open Filter Topology
variable {d L : ℕ} (J h β : ℝ)

theorem pow_prefix (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (I : Finset (TorusSite d L))
    {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ * I.card ≤ 1) {f g : Obs d L}
    (hs : ∀ u : Obs d L, Monotone u → pair J h β u f ≤ pair J h β u g)
    {u : Obs d L} (hu : Monotone u) (n : ℕ) :
    pair J h β u (((1+δ • part J h β I)^n) f) ≤ pair J h β u (((1+δ • part J h β I)^n) g) := by
  induction n generalizing u with
  | zero => rw [pow_zero]; exact hs u hu
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,euler_adj J h β hl,euler_adj J h β hl]
    exact ih (euler_mono J h β hJ hb I hδ h₁ hu)

theorem pair_limit (I : Finset (TorusSite d L)) (t : ℝ) (ht : 0 ≤ t) (u f : Obs d L) :
    Tendsto (fun n : ℕ => pair J h β u (((1 + (t/n) • part J h β I)^n) f))
      atTop (𝓝 (pair J h β u (evolveAt (part J h β I) t f))) := by
  have hc : Continuous (fun Q : Obs d L →L[ℝ] Obs d L => pair J h β u (Q f)) := by
    unfold pair
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_apply i).comp (continuous_id.clm_apply continuous_const))
  exact hc.continuousAt.tendsto.comp (euler_limit (part J h β I) t ht)

theorem eligible (I : Finset (TorusSite d L)) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, t/n * I.card ≤ 1 := by
  have he := (tendsto_const_div_atTop_nhds_zero_nat t).mul_const (I.card : ℝ)
  rw [zero_mul] at he
  exact he.eventually (ge_mem_nhds zero_lt_one)

theorem flow_order (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {I S : Finset (TorusSite d L)} (hs : I ⊆ S) (t : ℝ) (ht : 0 ≤ t)
    {u f : Obs d L} (hu : Monotone u) (hf : Monotone f) :
    pair J h β u (evolveAt (part J h β S) t f) ≤ pair J h β u (evolveAt (part J h β I) t f) := by
  refine le_of_tendsto_of_tendsto (pair_limit J h β S t ht u f)
    (pair_limit J h β I t ht u f) ?_
  filter_upwards [eligible S t] with n hn
  exact pow_order J h β hl hJ hb hs (by positivity) hn hu hf n

theorem flow_prefix (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (t : ℝ) (ht : 0 ≤ t) {f g : Obs d L}
    (hs : ∀ u : Obs d L, Monotone u → pair J h β u f ≤ pair J h β u g)
    {u : Obs d L} (hu : Monotone u) :
    pair J h β u (evolveAt (part J h β I) t f) ≤ pair J h β u (evolveAt (part J h β I) t g) := by
  refine le_of_tendsto_of_tendsto (pair_limit J h β I t ht u f)
    (pair_limit J h β I t ht u g) ?_
  filter_upwards [eligible I t] with n hn
  exact pow_prefix J h β hl hJ hb I (by positivity) hn hs hu n

theorem flow (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (t T : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T)
    {f : Obs d L} (hf : Monotone f) :
    let Q := heatQ (torusProb (d := d) (b := L) J h β)
    let g := evolveAt (part J h β I) T f
    evolveAt Q (t+T) f (fun _ => true) ≤ evolveAt Q t g (fun _ => true) ∧
    evolveAt Q t g (fun _ => false) ≤ evolveAt Q (t+T) f (fun _ => false) := by
  have he : ∀ u : Obs d L, Monotone u →
      pair J h β u (evolveAt (part J h β Finset.univ) T f) ≤
        pair J h β u (evolveAt (part J h β I) T f) := fun _ hu =>
    flow_order J h β hl hJ hb (Finset.subset_univ I) T hT hu hf
  have hs := endpoints J h β (fun _ hu =>
    flow_prefix J h β hl hJ hb Finset.univ t ht he hu)
  dsimp only
  rw [part_full] at hs
  unfold evolveAt
  rw [EntryFlow.exp_add (heatQ (torusProb (d := d) (b := L) J h β)) t T]
  exact hs

end
end IsingStability.Stopped.Censor

