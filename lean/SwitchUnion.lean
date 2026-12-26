import Proposition35

/-!
# Switching with the exact union of affected centres

The maximum weighted incidence is optimal for the finite sum over
arbitrary nonnegative profiles. This says nothing about which profiles
are attained by observables or about sharpness of the dynamical bound.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) [∀ a, DecidablePred (P a)] (w : A → ℝ)

def switchUnion : ℝ :=
  Finset.univ.sup' (by
    have hl : 0 < L := lt_of_lt_of_le (by norm_num : 0 < 3) hL
    exact ⟨fun _ => ⟨0,hl⟩, Finset.mem_univ _⟩) (switchLoad R P w)

theorem switchLoad_le_union (l : TorusSite d L) :
    switchLoad R P w l ≤ switchUnion hL R P w :=
  Finset.le_sup' _ (Finset.mem_univ l)

theorem switchUnion_nonneg (hw : ∀ a, 0 ≤ w a) : 0 ≤ switchUnion hL R P w := by
  refine le_trans ?_ (switchLoad_le_union hL R P w (fun _ => ⟨0,by omega⟩))
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (hw a)
  · exact le_rfl

theorem switchUnion_le_ball (hw : ∀ a, 0 ≤ w a)
    (H : ℝ) (hload : WeightBound P w H) (o : TorusSite d L) :
    switchUnion hL R P w ≤ H * ((geoBall o R).card : ℝ) := by
  refine Finset.sup'_le _ _ fun l _ => ?_
  exact (switchLoad_le R P w hw _ (fun k => by rw [geoBall_card_eq k o]) l).trans
    (mul_le_mul_of_nonneg_right (hload l) (Nat.cast_nonneg _))

theorem switchUnion_optimal (C : ℝ) :
    (∀ q : TorusSite d L → ℝ, (∀ l, 0 ≤ q l) →
      ∑ l, switchLoad R P w l * q l ≤ C * ∑ l, q l) ↔ switchUnion hL R P w ≤ C := by
  constructor
  · intro h
    refine Finset.sup'_le _ _ fun l _ => ?_
    have hl := h (fun k => if k = l then 1 else 0) (fun k => by split <;> simp)
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      using hl
  · intro hc q hq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right ((switchLoad_le_union hL R P w l).trans hc) (hq l)

theorem switching_union {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
    (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * switchUnion hL R P (perturbWeight P K) * expBudget (reducedRate d H) T * totalQ O :=
  switching_by_load hL R J h β κ ε P K hk he hK T hT O _ (reducedRate_pos d H hH)
    (fun t ht => (reduced_propagation_bound J h β κ ε P K hk he he1 hK
      hL H hH hload Finset.univ).total t ht O)
    _ (switchUnion_nonneg hL R P _ (perturbWeight_nonneg P K))
    (switchLoad_le_union hL R P _)

end
end IsingStability.Stopped
