import MixingDistance
import TraceContract

/-!
# Lemma 2.2, including a general limiting projection

The error at time s is a traceless Hermitian in the kernel of X.
One may propagate it by S t or by S t − X. Each choice yields a bound.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
  (S : ℝ → EndBlock U) (X : EndBlock U) (hs : StateSemigroup S) (hx : StateProjection S X)

include hs hx in
theorem mixing_error_bound (t : ℝ) (ht : 0 ≤ t) (Y : Block U)
    (hy : Y.IsHermitian) (htr : matrixTrace U Y = 0) :
    traceNorm ((S t - X) Y) ≤ mixingDistance S X t * traceNorm Y :=
  traceless_bound (S t - X) (mixingDistance S X t) (fun ρ hρ => by
    rw [LinearMap.sub_apply]
    exact mixing_test S X hs hx t ht ρ hρ) Y hy htr

include hs hx in
theorem mixing_step (t s : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ s) :
    mixingDistance S X (t+s) ≤ min 1 (mixingDistance S X t) * mixingDistance S X s := by
  apply mixing_le
  intro ρ hρ
  let Y := S s ρ - X ρ
  have hy : Y.IsHermitian :=
    (state_hermitian (hs.state s hu ρ hρ)).sub (state_hermitian (hx.state ρ hρ))
  have htr : matrixTrace U Y = 0 := by
    unfold Y
    rw [map_sub, (hs.state s hu ρ hρ).2,
      (hx.state ρ hρ).2, sub_self]
  have hxY : X Y = 0 := by
    unfold Y
    rw [map_sub, hx.right s hu ρ hρ, hx.idem ρ hρ, sub_self]
  have hsu : S (t+s) ρ - X ρ = S t Y := by
    unfold Y
    rw [hs.add t s ht hu, map_sub, hx.left t ht ρ hρ]
  rw [hsu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixing_test S X hs hx s hu ρ hρ)
    (le_min zero_le_one (mixing_bounds S X hs hx t ht).1))
  rcases le_total 1 (mixingDistance S X t) with h1 | h1
  · rw [min_eq_left h1, one_mul]
    exact traceNorm_contract (S t) (hs.state t ht) Y hy
  rw [min_eq_right h1]
  have h := mixing_error_bound S X hs hx t ht Y hy htr
  rwa [LinearMap.sub_apply, hxY, sub_zero] at h

include hs hx in
theorem mixing_at_successive_times : SuccessiveMixing S X := by
  constructor
  · intro s hu t _ hst
    have ht := sub_nonneg.mpr hst
    have h := mixing_step S X hs hx (t-s) s ht hu
    rw [sub_add_cancel] at h
    exact h.trans (mul_le_of_le_one_left (mixing_bounds S X hs hx s hu).1 (min_le_left _ _))
  · intro t s ht hu
    exact (mixing_step S X hs hx t s ht hu).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (mixing_bounds S X hs hx s hu).1)

include hs in
theorem mixing_of_limit (hlim : ∀ ρ, IsState ρ → Tendsto (fun t => S t ρ) atTop (𝓝 (X ρ))) :
    SuccessiveMixing S X :=
  mixing_at_successive_times S X hs (projection_of_limit S hs X hlim)

include hs in
theorem mixing_of_invariant (σ : Block U) (hσ : IsState σ) (hi : ∀ t, 0 ≤ t → S t σ = σ) :
    SuccessiveMixing S (replacement σ) :=
  mixing_at_successive_times S _ hs (projection_of_invariant S hs σ hσ hi)

theorem mixing_stationary (D : EndBlock U) (hD : IsGKLS D) (σ : Block U)
    (hσ : StationaryState D σ) : SuccessiveMixing (flowLinear D) (replacement σ) :=
  mixing_at_successive_times _ _ (gkls_semigroup D hD) (gkls_replacement D hD σ hσ)

end
end IsingStability.Stopped
