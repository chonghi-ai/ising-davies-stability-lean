import PhaseMean
import TorusLimit

/-!
# Thermodynamic spin means and the factor two

Both extremal means are constructed without reference to infinite-volume
sample paths. The difference of their limits is twice the scalar gap.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def sideMean (d : ℕ) (J h β : ℝ) (a : Bool) (t : ℝ) (b : ℕ) : ℝ :=
  if hb : 3 ≤ b then
    let j : TorusSite d b := fun _ => ⟨0,by omega⟩
    evolveAt (heatQ (torusProb J h β)) t (spinObs j) (fun _ => a)
  else 0

def phaseMean (d : ℕ) (J h β : ℝ) (a : Bool) (t : ℝ) : ℝ :=
  limUnder atTop (sideMean d J h β a t)

theorem sideMean_eq {d b : ℕ} (hb : 3 ≤ b) (J h β : ℝ) (a : Bool) (t : ℝ)
    (x : TorusSite d b) :
    sideMean d J h β a t b = evolveAt (heatQ (torusProb J h β)) t (spinObs x) (fun _ => a) := by
  let j : TorusSite d b := fun _ => ⟨0,by omega⟩
  let e := torusTranslation j x
  have hc := ((heatQ_commute (torusProb J h β) e (torusProb_translation j x J h β)).smul_left t).exp_left.eq
  have he : evolveAt (heatQ (torusProb J h β)) t (spinObs (torusTranslation j x j)) (fun _ => a) =
      evolveAt (heatQ (torusProb J h β)) t (spinObs j) (fun _ => a) :=
    congrArg (fun M : (Spin (TorusSite d b) → ℝ) →L[ℝ] (Spin (TorusSite d b) → ℝ) =>
      M (spinObs j) (fun _ => a)) hc
  rw [torusTranslation_here] at he
  rw [sideMean,dite_eq_left hb]
  exact he.symm

variable {d : ℕ} (hd : 0 < d) (J h β : ℝ)
include hd

theorem pair_mean_bound (a : Bool) (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b c : ℕ) (hb : 2*R+3 ≤ b) (hc : 2*R+3 ≤ c) :
    |sideMean d J h β a t b - sideMean d J h β a t c| ≤
      2 * (speedTerm d R t / (↑(2*d) : ℝ)) := by
  let A := TorusSite d b
  let B := TorusSite d c
  let j : A := fun _ => ⟨0,by omega⟩
  let φ : A → B := comparisonSite (by omega) j
  let p : A → Spin A → ℝ := torusProb J h β
  let q : B → Spin B → ℝ := torusProb J h β
  let s := heatThresholds p ∪ heatThresholds q
  have hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h'|h'
    · exact heatThresholds_bounds p (torusProb_mem J h β) _ h'
    · exact heatThresholds_bounds q (torusProb_mem J h β) _ h'
  have h1 : 1 ∈ s := Finset.mem_union_left _ (heatThresholds_one _)
  let e := matchedClock φ (torusDepth j) (R+1) (comparisonSite_injOn j hc)
  let f : B ↪ A ⊕ B := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  rw [sideMean_eq (by omega) J h β a t j, sideMean_eq (by omega) J h β a t (φ j)]
  refine spin_mean_compare e f s p q φ hs h1
    (fun i σ => Finset.mem_union_left _ (heatThresholds_mem p i σ))
    (fun i τ => Finset.mem_union_right _ (heatThresholds_mem q i τ))
    torusNbr (torusDepth j) d R hd hR (fun x => (torusNbr_card (by omega) x).le)
    (torusDepth_step j) ?_ ?_ j (torusDepth_self j) t ht a
  · intro x hx
    exact ite_eq_left (by omega : torusDepth j x ≤ R+1)
  · intro x hx
    exact comparison_prob_of_local j x R hb hc (by omega) J h β

theorem sideMean_cauchy (a : Bool) (t : ℝ) (ht : 0 ≤ t) :
    CauchySeq (sideMean d J h β a t) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hh := ((speedTerm_tendsto_zero d t).div_const (↑(2*d):ℝ)).const_mul 2
  rw [zero_div,mul_zero] at hh
  obtain ⟨R,hR,hεR⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hh.eventually (gt_mem_nhds hε))).exists
  refine ⟨2*R+3,fun b hb c hc => ?_⟩
  rw [Real.dist_eq]
  exact (pair_mean_bound hd J h β a t ht R hR b c hb hc).trans_lt hεR

theorem sideMean_tendsto (a : Bool) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (sideMean d J h β a t) atTop (𝓝 (phaseMean d J h β a t)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (sideMean_cauchy hd J h β a t ht)
  rw [phaseMean,hx.limUnder_eq]
  exact hx

theorem phaseMean_gap (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    phaseMean d J h β true t - phaseMean d J h β false t = 2 * uInfinity d J h β t := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((sideMean_tendsto hd J h β true t ht).sub (sideMean_tendsto hd J h β false t ht))
    ((torus_limit hd J h β hJ hβ t ht).2.const_mul 2)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
  simp only [sideGap_eq d J h β t b hb, sideMean, dite_eq_left hb, uTorus, heatGap]
  ring

end
end IsingStability.Stopped
