import CutPropagation
import ReducedTail

/-!
# Closing the stopped comparison on the physical family

The only perturbation weights in these statements are the induced
norms of the extended generators on observables. Neither a propagation
estimate nor an integral inequality is a hypothesis.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L b : ℕ} (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
  (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
  (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload in
theorem physical_stopped_bounds (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (propRate d κ H) :=
  torus_stopped_comparison hd R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO
    (perturbWeight P K) H (perturbWeight_nonneg P K) hH hload
    (cut_common_propagation _ R J h β κ ε P K hk he he1 hK T O) o

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload in
theorem reduced_stopped_bounds (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (reducedRate d H) :=
  stopped_sum_bounds _ R T _ O o (fun j =>
    torus_site_stop hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO)
    (reducedMatrix P (perturbWeight P K)) hd hT (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
    (reducedMatrix_nonneg P _ (perturbWeight_nonneg P K)) _ (reducedRate_nonneg d H hH)
    (reducedMatrix_column (by omega) P _ H hload)
    (cut_reduced_propagation _ R J h β κ ε P K hk he he1 hK T O)

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload in
theorem stopped_comparison :
    (∑ j, fullX j (torusCutFlow (by omega) R J h β κ ε P K j T (torusPinch j R O))) ≤
      boxVol d R * (uTorus d b (by omega) J h β T + 2 * speedTheta d (halfLayer R) T) *
        (∑ k, fullX k O) +
      boxVol d R * Real.exp (propRate d κ H * T) * speedTheta d (R-1) T *
        (∑ k, fullQ k O) :=
  (physical_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH hload (fun _ => ⟨0, by omega⟩)).original

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload in
theorem stopped_comparison_improved :
    (∑ j, fullX j (torusCutFlow (by omega) R J h β κ ε P K j T (torusPinch j R O))) ≤
      boxVol d (R-2) * (uTorus d b (by omega) J h β T + speedTheta d (halfLayer R) T) *
        (∑ k, fullX k O) +
      boxVol d R * Real.exp (reducedRate d H * T) * speedTheta d (R-1) T *
        (∑ k, fullQ k O) :=
  (reduced_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH hload (fun _ => ⟨0, by omega⟩)).core

include hd hr hl hb hJ hβ hk he he1 hK hO hH hload in
theorem stopped_short_radius (ht : 1 ≤ T)
    (hs : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ)) :
    stoppedSum (torusCutFlow (by omega) R J h β κ ε P K) R T O ≤
      (boxVol d (R-2) * uTorus d b (by omega) J h β T + boxVol d R * Real.exp (-T)) *
        totalQ O := by
  have ht0 := zero_le_one.trans ht
  have hcore := (reduced_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK
    T ht0 O hO H hH hload (fun _ => ⟨0, by omega⟩)).core
  have hu := (uTorus_mem d b (by omega) J h β T hJ hβ ht0).1
  have hw := mul_nonneg (boxVol_pos d (R-2)).le (liveFactor_nonneg d R T _ ht0 hu)
  refine hcore.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (totalX_le_totalQ O) hw) le_rfl).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (reduced_core_path_bound d R H T _ hH ht hs) (totalQ_nonneg O)

end
end IsingStability.Stopped
