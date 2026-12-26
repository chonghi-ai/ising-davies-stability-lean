import EntropyCalculus

/-! # The forward equation and exact entropy production with frozen spins -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def frozenDensity (x : Spin ↥I) (t : ℝ) (y : Spin ↥I) : ℝ :=
  frozenKernel J h β I τ t x y / frozenGibbs J h β I τ y

def frozenEntropy (x : Spin ↥I) (t : ℝ) : ℝ :=
  frozenEnt J h β I τ (frozenDensity J h β I τ x t)

theorem frozenDensity_mul (x : Spin ↥I) (t : ℝ) (y : Spin ↥I) :
    frozenGibbs J h β I τ y * frozenDensity J h β I τ x t y =
      frozenKernel J h β I τ t x y :=
  mul_div_cancel₀ _ (frozenGibbs_pos _ _ _ _ _ _).ne'

theorem frozenDensity_mass (x : Spin ↥I) (t : ℝ) (ht : 0 ≤ t) :
    (∑ y, frozenGibbs J h β I τ y * frozenDensity J h β I τ x t y) = 1 := by
  simp only [frozenDensity_mul,frozenKernel_sum J h β I τ t ht]

theorem frozenDensity_pos (hl : 3 ≤ L) (x : Spin ↥I) (t : ℝ) (ht : 0 < t) (y : Spin ↥I) :
    0 < frozenDensity J h β I τ x t y :=
  div_pos (frozenKernel_pos hl J h β I τ t ht x y) (frozenGibbs_pos _ _ _ _ _ _)

theorem frozenDensity_forward (hl : 3 ≤ L) (x : Spin ↥I) (t : ℝ) (f : Spin ↥I → ℝ) :
    evolveAt (heatQ (frozenProb J h β I τ)) t (heatQ (frozenProb J h β I τ) f) x =
    ∑ y, frozenGibbs J h β I τ y *
      (heatQ (frozenProb J h β I τ) (frozenDensity J h β I τ x t) y * f y) := by
  have he := frozenDirichlet_comm J h β I τ f (frozenDensity J h β I τ x t)
  rw [frozenDirichlet_eq J h β I τ hl, frozenDirichlet_eq J h β I τ hl, neg_inj] at he
  rw [← he,frozenKernel_test]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm _ (frozenDensity _ _ _ _ _ _ _ _),← mul_assoc,frozenDensity_mul]

theorem frozenDensity_deriv (hl : 3 ≤ L) (x : Spin ↥I) (t : ℝ) (y : Spin ↥I) :
    HasDerivAt (fun s => frozenDensity J h β I τ x s y)
      (heatQ (frozenProb J h β I τ) (frozenDensity J h β I τ x t) y) t := by
  let Q := heatQ (frozenProb J h β I τ)
  have hd : HasDerivAt (fun s => frozenKernel J h β I τ s x y)
      (evolveAt Q t (Q (Pi.single y 1)) x) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin ↥I => ℝ) x).hasFDerivAt.comp_hasDerivAt
      t (evolveAt_deriv_right Q t (Pi.single y 1))
  refine (hd.div_const (frozenGibbs J h β I τ y)).congr_deriv ?_
  unfold Q
  rw [frozenDensity_forward J h β I τ hl,Finset.sum_eq_single y]
  · simp [mul_div_cancel_left₀ _ (frozenGibbs_pos J h β I τ y).ne']
  · intro z _ hz
    simp [hz]
  simp

theorem frozenEntropy_cont (hl : 3 ≤ L) (x : Spin ↥I) :
    Continuous (frozenEntropy J h β I τ x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold frozenEntropy frozenEnt
  refine tendsto_finsetSum Finset.univ fun y _ => ?_
  exact ((entropy_mul_log_cont.tendsto _).comp
    (frozenDensity_deriv J h β I τ hl x t y).continuousAt.tendsto).const_mul _

theorem frozenEntropy_zero (x : Spin ↥I) :
    frozenEntropy J h β I τ x 0 = Real.log (1 / frozenGibbs J h β I τ x) := by
  rw [frozenEntropy,frozenEnt,Finset.sum_eq_single x]
  · rw [← mul_assoc,frozenDensity_mul]
    simp [frozenDensity,frozenKernel,evolveAt_zero]
  · intro z _ hz
    simp [frozenDensity,frozenKernel,evolveAt_zero,hz.symm]
  simp

theorem entropy_sum_deriv {U : Type} [Fintype U] (p : U → ℝ) (F : ℝ → U → ℝ) (G : U → ℝ)
    (t : ℝ) (hf : ∀ y, 0 < F t y) (hg : ∀ y, HasDerivAt (fun s => F s y) (G y) t)
    (hz : ∑ y, p y * G y = 0) :
    HasDerivAt (fun s => ∑ y, p y * (F s y * Real.log (F s y)))
      (∑ y, p y * (G y * Real.log (F t y))) t := by
  have hv (y : U) := (entropy_mul_log_deriv (hf y)).comp t (hg y)
  refine (HasDerivAt.fun_sum (u := Finset.univ)
    (fun y _ => (hv y).const_mul (p y))).congr_deriv ?_
  simp only [add_mul,one_mul,mul_add,Finset.sum_add_distrib,hz,zero_add]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm (Real.log _)]

theorem frozenEntropy_deriv (hl : 3 ≤ L) (x : Spin ↥I) (t : ℝ) (ht : 0 < t) :
    let f := frozenDensity J h β I τ x t
    HasDerivAt (frozenEntropy J h β I τ x)
      (-frozenDirichlet J h β I τ f (fun y => Real.log (f y))) t := by
  intro f
  rw [frozenDirichlet_eq J h β I τ hl,neg_neg]
  exact entropy_sum_deriv (frozenGibbs J h β I τ) (frozenDensity J h β I τ x)
    (heatQ (frozenProb J h β I τ) f) t (frozenDensity_pos J h β I τ hl x t ht)
    (frozenDensity_deriv J h β I τ hl x t) (frozenGibbs_generator J h β I τ hl f)

end
end IsingStability.Stopped
