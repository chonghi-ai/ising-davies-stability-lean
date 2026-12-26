import ZPinch
import DephasingSite

/-!
# Discarding coherences in a ball

The single-site decay estimate is applied only at sites missed by every
retained perturbation. The aggregate estimate counts each input spin
exactly as often as the size of the actual torus ball.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

include hJ hβ hk he hK hT

theorem torusCut_Z_decay (j i : TorusSite d L) (hi : i ∈ geoBall j R) :
    fullZ i (torusCutFlow hL R J h β κ ε P K j T O) ≤
      Real.exp (-(dephasingRate d J h β κ) * T) * fullZ i O := by
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact dephasing_site J h β κ ε P K _ hL hJ hβ hk he hK i
    (fun a ha => (mem_outsideTerms j R P a).mp ha i hi) T hT O

/-- Lemma 3.6 for the physical cut, including its commutation statement. -/
theorem discard_ball_coherences (j : TorusSite d L) :
    torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O) =
      torusPinch j R (torusCutFlow hL R J h β κ ε P K j T O) ∧
    fullX j (torusCutFlow hL R J h β κ ε P K j T O) ≤
      fullX j (torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O)) +
      Real.exp (-(dephasingRate d J h β κ) * T) * ∑ i ∈ geoBall j R, fullZ i O := by
  have hc := torusPinch_comm j R hL J h β κ ε P K hk he hK T O
  refine ⟨hc, ?_⟩
  rw [hc, torusPinch_eq_spinPinch, Finset.mul_sum]
  exact (spinPinch_X _ _ _).trans (add_le_add le_rfl (Finset.sum_le_sum
    (torusCut_Z_decay hL R J h β κ ε P K hJ hβ hk he hK T hT O j)))

theorem discard_ball_coherences_sum (o : TorusSite d L) :
    (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) ≤
      stoppedSum (torusCutFlow hL R J h β κ ε P K) R T O +
      ((geoBall o R).card : ℝ) * Real.exp (-(dephasingRate d J h β κ) * T) * totalZ O := by
  refine (Finset.sum_le_sum fun j _ =>
    (discard_ball_coherences hL R J h β κ ε P K hJ hβ hk he hK T hT O j).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, geoBall_sum_card o, mul_left_comm, ← mul_assoc]
  exact le_rfl

theorem discard_ball_coherences_box :
    (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) ≤
      stoppedSum (torusCutFlow hL R J h β κ ε P K) R T O +
      boxVol d R * Real.exp (-(dephasingRate d J h β κ) * T) * totalZ O := by
  let o : TorusSite d L := fun _ => ⟨0, by omega⟩
  refine (discard_ball_coherences_sum hL R J h β κ ε P K hJ hβ hk he hK T hT O o).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (geoBall_le_box o R) (Real.exp_pos _).le) (totalZ_nonneg O))

end
end IsingStability.Stopped
