import SpinEquation

/-!
# Comparing finite heat-bath observables with a common word

Every realized word is a monotone map. An inequality for all such
maps survives averaging and the continuous-time limit.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] (p : V → Spin V → ℝ)
  (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, Monotone (p i))

include hp hm

theorem heat_compare_tests (t : ℝ) (ht : 0 ≤ t)
    (f g : Spin V → ℝ) (x y z w : Spin V)
    (h : ∀ R : Spin V → Spin V, Monotone R → f (R x) - f (R y) ≤ g (R z) - g (R w)) :
    evolveAt (heatQ p) t f x - evolveAt (heatQ p) t f y ≤
    evolveAt (heatQ p) t g z - evolveAt (heatQ p) t g w := by
  let s := heatThresholds p
  have hs := heatThresholds_bounds p hp
  have h1 := heatThresholds_one p
  have hmem := heatThresholds_mem p
  have hc (a : Spin V) (F : Spin V → ℝ) : Continuous
      (fun A : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) => A F a) :=
    (continuous_apply a).comp (continuous_id.clm_apply continuous_const)
  have he (a : Spin V) (F : Spin V → ℝ) := (hc a F).continuousAt.tendsto.comp
    (euler_limit (heatQ p) t ht)
  apply le_of_tendsto_of_tendsto ((he x f).sub (he y f)) ((he z g).sub (he w g))
  filter_upwards [eventual_word_law V s hs h1 t ht] with n hn
  simp only [Function.comp_apply, ← heatRun_mean p s hs h1 hmem, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← smul_sub, ← smul_sub, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h _ (heatRun_mono p s hm a)) (hn.2.2.1 a)

theorem heat_order (t : ℝ) (ht : 0 ≤ t) (g : Spin V → ℝ) (hg : Monotone g) :
    Monotone (evolveAt (heatQ p) t g) := by
  intro x y hxy
  have h := heat_compare_tests p hp hm t ht g g x x y x
    (fun R hR => by rw [sub_self]; exact sub_nonneg.mpr (hg (hR hxy)))
  rwa [sub_self,sub_nonneg] at h

theorem spinContrast_nonneg (t : ℝ) (ht : 0 ≤ t) (g : Spin V → ℝ) (hg : Monotone g) :
    0 ≤ spinContrast p t g :=
  div_nonneg (sub_nonneg.mpr
    (heat_order p hp hm t ht g hg (fun _ => Bool.false_le true))) (by norm_num)

end
end IsingStability.Stopped

