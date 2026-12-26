import PhaseAtoms
import PhaseTransfer

/-!
# Identifying the two mean limits from window marginals

At each fixed time and for each sign, any consistent choice of the
numerical origin mean across the separate signed windows must be the
limit of the finite torus means. No joint sample space over windows
is assumed in this implication.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem signed_window_compare {A : Type} [DecidableEq A] [Fintype A]
    (s : Finset ℝ) (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ)
    (x : A) (b : Bool) (t y : ℝ)
    (hg : SignedWindow s p depth k x b t y) (ht : 0 ≤ t) (hk : 1 ≤ k)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : A → Finset A) (D : ℕ) (hD : 0 < D) (hdegree : ∀ z, (N z).card ≤ D)
    (hstep : ∀ u v, v ∈ N u → depth v ≤ depth u + 1)
    (hl : ∀ i, ∀ σ τ, (∀ j ∈ N i, σ j = τ j) → p i σ = p i τ)
    (hx : depth x = 0) (hp : ∀ i σ, p i σ ∈ s) :
    |y - evolveAt (heatQ p) t (spinObs x) (fun _ => b)| ≤
      2 * (((D:ℝ)*t)^k / (k.factorial:ℝ) / (D:ℝ)) := by
  obtain ⟨q,hq,hm,hL,he⟩ := hg
  let r := (Fintype.card A:ℝ)
  have : Nonempty A := ⟨x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div, div_self hr.ne']
  have hy := poisson_heat_observable p r hr t (spinObs x) (fun _ => b)
  have hw := (poisson_moment D k hk hD r t hr).mul_left 2
  have hbound (n : ℕ) :
      |(∑ u, ∑ m, signedMoment x b (q n u m)) -
        poissonWeight (r*t) n * ((1 + (1/r) • heatQ p)^n) (spinObs x) (fun _ => b)| ≤
      2 * (poissonWeight (r*t) n * speedBin D true n k (1/r)) := by
    rw [← heatRun_mean p s hs h1 hp]
    refine (signed_word_error s p depth k x b hp q t hq hm hL n).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold poissonWeight; positivity)
    exact exterior_binomial s p depth k hs h1 _ (by positivity) hsize N D hdegree hstep hl n x hx
  exact abs_sub_le_iff.mpr ⟨hasSum_le (fun n => (abs_sub_le_iff.mp (hbound n)).1)
    (he.sub hy) hw,hasSum_le (fun n => (abs_sub_le_iff.mp (hbound n)).2) (hy.sub he) hw⟩

def SignedClockInput (d : ℕ) (J h β : ℝ) (m : Bool → ℝ → ℝ) : Prop :=
  ∀ a t, 0 ≤ t → ∀ R : ℕ, 1 ≤ R →
    let b := 2*R+3
    let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
    let p := torusProb (d := d) (b := b) J h β
    SignedWindow (heatThresholds p) p (torusDepth x) (R+1) x a t (m a t)

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ) (m : Bool → ℝ → ℝ)
    (hg : SignedClockInput d J h β m)
include hd hg

theorem signed_window_bound (a : Bool) (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R) :
    |m a t - sideMean d J h β a t (2*R+3)| ≤
      2 * (speedTerm d (R+1) t / (↑(2*d) : ℝ)) := by
  let b := 2*R+3
  let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
  let p := torusProb (d := d) (b := b) J h β
  rw [sideMean_eq (by omega) J h β a t x]
  refine signed_window_compare (heatThresholds p) p (torusDepth x) (R+1) x a t _
    (hg a t ht R hR) ht (Nat.succ_pos _) (heatThresholds_bounds p (torusProb_mem J h β))
    (heatThresholds_one p) torusNbr (2*d) (by positivity)
    (fun i => (torusNbr_card (by unfold b; omega) i).le) (torusDepth_step x) ?_
    (torusDepth_self x) (heatThresholds_mem p)
  intro i σ τ ha
  have he : (∑ j ∈ torusNbr i, spinSign (σ j)) = ∑ j ∈ torusNbr i, spinSign (τ j) :=
    Finset.sum_congr rfl fun j hj => congrArg spinSign (ha j hj)
  simp only [p,torusProb,graphField,he]

theorem mean_bridge_of_signed_clock : MeanBridge d J h β m := by
  apply (mean_bridge_iff hd J h β m).mpr
  intro a t ht
  have hs : Tendsto (fun R : ℕ => 2*R+3) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+3 by omega) tendsto_id
  have hc := (sideMean_tendsto hd J h β a t ht).comp hs
  have he := (((speedTerm_tendsto_zero d t).comp (tendsto_add_atTop_nat 1)).div_const
    (↑(2*d) : ℝ)).const_mul 2
  rw [zero_div,mul_zero] at he
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := m a t)).sub hc).abs he ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with R hR
  exact signed_window_bound hd J h β m hg a t ht R hR

end
end IsingStability.Stopped
