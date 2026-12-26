import CrossSum
import PropagationMatrix

/-!
# Lemma 4.1 on the target torus

The surviving part is unconditional. For the published exit coefficient
the remaining dynamical premise is a restricted form of Lemma 3.3.
The full list of interaction supports supplies a single comparison matrix.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L b : ℕ} (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L)
  (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
  [∀ a, DecidablePred (P a)] (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
  (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)

include hd hr hl hb hJ hβ hk he hK hT hO in
theorem torus_stopped_norm (o : TorusSite d L) :
    let F := torusCutFlow (by omega) R J h β κ ε P K
    let u := uTorus d b (by omega) J h β T
    let cost := ((L^d : ℕ) : ℝ) * (speedTerm d (R-1) T * (2 * ‖O‖))
    stoppedSum F R T O ≤ liveCoeff o R T u * totalX O + cost ∧
    stoppedSum F R T O ≤
      boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) * totalX O + cost := by
  intro F u cost
  have H := cross_sum_norm F R T u O o (fun j =>
    torus_site_stop hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO)
  have hu := (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
  exact ⟨H, H.trans (add_le_add (mul_le_mul_of_nonneg_right
    (liveCoeff_box o R T u hd hT hu) (totalX_nonneg O)) le_rfl)⟩

variable (w : A → ℝ) (H : ℝ) (hw : ∀ a, 0 ≤ w a) (hH : 0 ≤ H)
    (hload : WeightBound P w H)

include hd hr hl hb hJ hβ hk he hK hT hO hw hH hload in
theorem torus_stopped_comparison
    (hp : CommonPropagation (torusCutFlow (by omega) R J h β κ ε P K) R T O (propMatrix κ P w))
    (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (propRate d κ H) :=
  stopped_sum_bounds _ R T _ O o (fun j =>
    torus_site_stop hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO)
    (propMatrix κ P w) hd hT (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
    (propMatrix_nonneg κ P w hk hw) _ (propRate_nonneg d κ H hk hH)
    (propMatrix_column (by omega) κ P w H hk hw hload) hp

/- In the original volume convention the prefactor of θ is one. -/
include hd hr hl hb hJ hβ hk he hK hT hO hw hH hload in
theorem stopped_comparison_of_propagation
    (hp : CommonPropagation (torusCutFlow (by omega) R J h β κ ε P K) R T O (propMatrix κ P w)) :
    (∑ j, fullX j (torusCutFlow (by omega) R J h β κ ε P K j T (torusPinch j R O))) ≤
      boxVol d R * (uTorus d b (by omega) J h β T + speedTheta d (halfLayer R) T) *
        (∑ k, fullX k O) +
      boxVol d R * Real.exp (propRate d κ H * T) * speedTheta d (R-1) T *
        (∑ k, fullQ k O) :=
  (torus_stopped_comparison hd R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO
    w H hw hH hload hp (fun _ => ⟨0, by omega⟩)).one

end
end IsingStability.Stopped
