import DephasingComm
import CutPropagation

/-!
# Removing off-diagonal entries on an arbitrary set of spins

The entrywise projection agrees with the succession of single-site
averages in any order. Its error applied to the X difference gives
a bound by mixed differences before using separate Z oscillations.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

section Spin
variable {V : Type} [Fintype V] [DecidableEq V]

def spinPinch (B : Finset V) (O : Block (Spin V)) : Block (Spin V) :=
  Matrix.of fun σ τ => if ∀ i ∈ B, σ i = τ i then O σ τ else 0

theorem spinPinch_empty (O : Block (Spin V)) : spinPinch ∅ O = O := by
  ext σ τ
  simp [spinPinch]

theorem spinPinch_insert (i : V) (B : Finset V) (O : Block (Spin V)) :
    spinPinch (insert i B) O = spinHalf i true (spinPinch B O) := by
  ext σ τ
  rw [spinHalf_apply, Matrix.smul_apply, Matrix.add_apply, spinAd_Z_apply, one_div]
  by_cases h : σ i = τ i
  · rw [ite_eq_left h, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    simp [spinPinch, h]
  · rw [ite_eq_right h, add_neg_cancel, smul_zero]
    simp [spinPinch, h]

theorem spinPinch_comm (B : Finset V) (D : EndBlock (Spin V))
    (hc : ∀ i ∈ B, ∀ O, D (spinAd i true O) = spinAd i true (D O))
    (O : Block (Spin V)) : D (spinPinch B O) = spinPinch B (D O) := by
  induction B using Finset.induction_on with
  | empty => rw [spinPinch_empty, spinPinch_empty]
  | insert i B _ ih =>
    rw [spinPinch_insert, spinPinch_insert, spinHalf_apply, spinHalf_apply, map_smul,
      map_add, hc i (Finset.mem_insert_self _ _), ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))]

theorem spinPinch_error (B : Finset V) (O : Block (Spin V)) :
    ‖O - spinPinch B O‖ ≤ (1/2:ℝ) * ∑ i ∈ B, fullZ i O := by
  induction B using Finset.induction_on with
  | empty => simp [spinPinch_empty]
  | insert i B hi ih =>
    rw [spinPinch_insert, Finset.sum_insert hi, mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub O (spinHalf i true O) _).trans ?_
    rw [spinHalf_sub, ← map_sub]
    exact add_le_add le_rfl ((spinHalf_norm _ _ _).trans ih)

theorem spinPinch_mixed (B : Finset V) (j : V) (O : Block (Spin V)) :
    fullX j O ≤ fullX j (spinPinch B O) +
      (1/2:ℝ) * ∑ i ∈ B, fullZ i (spinAd j false O - O) := by
  let Y := spinAd j false O - O
  have hm : spinPinch B Y = spinAd j false (spinPinch B O) - spinPinch B O := by
    rw [spinPinch_comm B (spinAd j false) (fun i _ => spinAd_comm j false i true)]
    ext σ τ
    simp only [Y, spinPinch, Matrix.of_apply, Matrix.sub_apply]
    split <;> simp
  have hl : ‖spinPinch B Y‖ = fullX j (spinPinch B O) := by rw [hm]; rfl
  rw [← hl]
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le Y (spinPinch B Y)).trans (spinPinch_error B Y))

theorem spinPinch_X (B : Finset V) (j : V) (O : Block (Spin V)) :
    fullX j O ≤ fullX j (spinPinch B O) + ∑ i ∈ B, fullZ i O := by
  refine (spinPinch_mixed B j O).trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let Y := spinAd i true O - O
  change (1/2:ℝ) * ‖spinAd i true (spinAd j false O - O) - (spinAd j false O - O)‖ ≤ ‖Y‖
  rw [map_sub, spinAd_comm i true j false, sub_sub_sub_comm, ← map_sub]
  have hn := norm_sub_le (spinAd j false Y) Y
  rw [spinAd_norm] at hn
  change (1/2:ℝ) * ‖spinAd j false Y - Y‖ ≤ ‖Y‖
  linarith

end Spin

variable {d L : ℕ} (j : TorusSite d L) (R : ℕ)

theorem torusPinch_eq_spinPinch (O : Block (Spin (TorusSite d L))) :
    torusPinch j R O = spinPinch (geoBall j R) O := by
  ext σ τ
  exact torus_globalPinch_apply j R O σ τ

variable (hL : 3 ≤ L) (J h β κ ε : ℝ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))

include hk he hK in
theorem torusPinch_comm (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    torusCutFlow hL R J h β κ ε P K j t (torusPinch j R O) =
      torusPinch j R (torusCutFlow hL R J h β κ ε P K j t O) := by
  simp only [torus_cut_evolution hL R J h β κ ε P K hk he hK, torusPinch_eq_spinPinch,
    ← flowLinear_apply]
  refine spinPinch_comm _ _ (fun i hi => ?_) O
  exact family_Z_comm J h β κ ε P K _ hK i (fun a ha => (mem_outsideTerms j R P a).mp ha i hi) t

end
end IsingStability.Stopped
