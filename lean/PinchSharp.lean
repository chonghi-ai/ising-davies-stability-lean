import Lemma36

/-!
# Sharpness of the loss from pinching

A single Pauli Y at a measured site is killed by pinching. At that
site the X and Z oscillations are equal and strictly positive. All
other Z oscillations vanish.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (i : V)

def spinY (i : V) : Block (Spin V) := pauliY (fullFlip i) (fun σ => σ i)

theorem spinY_symmetry : (spinY i).IsHermitian ∧ spinY i * spinY i = 1 :=
  pauliY_symmetry (fullFlip i) (fun σ => σ i) (fullFlip_involutive i)
    (fun σ => by simp [fullFlip])

theorem spinY_X : spinAd i false (spinY i) = -spinY i := by
  ext σ τ
  rw [spinAd_X_apply, Matrix.neg_apply]
  simp only [spinY, pauliY, rowFlip, Matrix.of_apply, (fullFlip i).injective.eq_iff]
  by_cases he : fullFlip i σ = τ
  · rw [ite_eq_left he, ite_eq_left he]
    by_cases hi : σ i = true <;> simp [fullFlip, hi]
  · rw [ite_eq_right he, ite_eq_right he, neg_zero]

theorem spinY_Z (k : V) : spinAd k true (spinY i) = if k = i then -spinY i else spinY i := by
  ext σ τ
  rw [spinAd_Z_apply]
  by_cases he : fullFlip i σ = τ
  · subst τ
    by_cases hk : k = i
    · subst k
      cases hi : σ i <;> simp [fullFlip, hi]
    · simp [fullFlip, hk]
  · split_ifs <;> simp [spinY, pauliY, rowFlip, he]

variable (B : Finset V) (hi : i ∈ B)

include hi in
theorem spinPinch_spinY : spinPinch B (spinY i) = 0 := by
  ext σ τ
  by_cases he : fullFlip i σ = τ
  · subst τ
    have hn : ¬ ∀ k ∈ B, σ k = fullFlip i σ k := by
      intro h
      have hh := h i hi
      cases hx : σ i <;> simp [fullFlip, hx] at hh
    simp [spinPinch, hn]
  · simp [spinPinch, spinY, pauliY, rowFlip, he]

include hi in
theorem spinPinch_extremizer :
    0 < fullX i (spinY i) ∧ (∑ k ∈ B, fullZ k (spinY i)) = fullX i (spinY i) := by
  have hx : fullX i (spinY i) = ‖-spinY i - spinY i‖ := by rw [← spinY_X i]; rfl
  rw [hx]
  constructor
  · apply norm_sub_pos_iff.mpr
    intro he
    have h := (spinY_symmetry i).2
    have hz : spinY i = 0 := by
      ext σ τ
      exact neg_eq_self.mp (congrArg (fun M : Block (Spin V) => M σ τ) he)
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  · rw [Finset.sum_eq_single_of_mem i hi]
    · change ‖spinAd i true (spinY i) - spinY i‖ = _
      rw [spinY_Z, ite_eq_left rfl]
    · intro k _ hk
      change ‖spinAd k true (spinY i) - spinY i‖ = _
      rw [spinY_Z, ite_eq_right hk, sub_self, norm_zero]

include hi in
theorem spinPinch_sharp (c : ℝ) :
    (∀ O : Block (Spin V), O.IsHermitian →
      fullX i O ≤ fullX i (spinPinch B O) + c * ∑ k ∈ B, fullZ k O) ↔ 1 ≤ c := by
  constructor
  · intro hc
    have h := hc (spinY i) (spinY_symmetry i).1
    obtain ⟨hp,he⟩ := spinPinch_extremizer i B hi
    have hx : fullX i (0 : Block (Spin V)) = 0 := by simp [fullX]
    rw [spinPinch_spinY i B hi, hx, zero_add, he] at h
    exact le_of_mul_le_mul_right ((one_mul _).le.trans h) hp
  · intro hc O _
    exact (spinPinch_X B i O).trans (add_le_add le_rfl
      (le_mul_of_one_le_left (Finset.sum_nonneg fun k _ => fullZ_nonneg k O) hc))

/-- The constant in Lemma 3.6 is optimal uniformly over times T ≥ 0,
even if the observables are required to be Hermitian. -/
theorem discard_ball_coherences_sharp {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (j : TorusSite d L) (c : ℝ) :
    (∀ T : ℝ, 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
      fullX j (torusCutFlow hL R J h β κ ε P K j T O) ≤
        fullX j (torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O)) +
        c * Real.exp (-(dephasingRate d J h β κ) * T) * ∑ k ∈ geoBall j R, fullZ k O) ↔
    1 ≤ c := by
  constructor
  · intro hc
    have hj : j ∈ geoBall j R := by rw [mem_geoBall, torusDepth_self]; exact Nat.zero_le _
    apply (spinPinch_sharp j (geoBall j R) hj c).mp
    intro O hO
    simpa only [torus_cut_evolution hL R J h β κ ε P K hk he hK, entryFlow_at_zero,
      torusPinch_eq_spinPinch, mul_zero, Real.exp_zero, mul_one] using hc 0 le_rfl O hO
  · intro hc T hT O _
    refine (discard_ball_coherences hL R J h β κ ε P K hJ hβ hk he hK T hT O j).2.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.exp_pos _).le hc)
      (Finset.sum_nonneg fun k _ => fullZ_nonneg k O))

end
end IsingStability.Stopped
