import SpeedRecurrence
import SpeedBinomial

/-!
# Exact-length estimates for both directions

Induction on the number of letters counts choices of increasing or
decreasing time indices by Pascal's identity. The step size stays fixed.
No sum over lengths greater than the requested distance is necessary.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {C S E V : Type} [Fintype V] {D : ℕ} {g : ShellGraph C S E}
    (G : SpeedGeometry g D) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsize : (Fintype.card V:ℝ)*δ ≤ 1)

include hs h1 hδ hsize

theorem scanFar_binomial (rev : Bool) (x : C ⊕ S) (n ℓ : ℕ) :
    wordEvent (tossMass V s δ) n (scanFar G ψ s rev x ℓ) ≤ speedBin D rev n ℓ δ := by
  have hu := tossMass_total V s hs h1 δ
  have hw := tossMass_nonneg V s hs hδ hsize
  have hz (z : C ⊕ S) (m : ℕ) :
      wordEvent (tossMass V s δ) m (scanFar G ψ s rev z 0) ≤ speedBin D rev m 0 δ := by
    rw [speedBin_zero, ← wordEvent_all _ hu m]
    exact wordEvent_mono _ hw fun _ _ => trivial
  induction n generalizing x ℓ with
  | zero =>
    cases ℓ with
    | zero => exact hz _ _
    | succ ℓ =>
      rw [speedBin_eq_zero_of_lt _ _ _ _ _ (Nat.succ_pos _)]
      simp [wordEvent, eventFlag, scanFar_empty G ψ s rev x ℓ]
  | succ n ih =>
    cases ℓ with
    | zero => exact hz _ _
    | succ ℓ =>
      by_cases he : rev = true ∧ ℓ = 0
      · obtain ⟨rfl, rfl⟩ := he
        rw [speedBin_one_back]
        exact (scanFar_backward_one s hs h1 δ hδ hsize G ψ x n).trans
          (add_le_add (ih x 1) le_rfl)
      have hstep : rev = true → ℓ ≠ 0 := fun hr hl => he ⟨hr,hl⟩
      rw [speedBin_step D rev n ℓ δ hstep]
      refine (scanFar_recurrence s hs h1 δ hδ hsize G ψ rev x n ℓ).trans
        (add_le_add (ih x _) ?_)
      calc
        _ ≤ ∑ _y ∈ G.near x, δ * speedBin D rev n ℓ δ :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y ℓ) hδ
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree x))
            (mul_nonneg hδ (speedBin_nonneg _ _ _ _ _ hδ))

theorem scanFar_impossible (rev : Bool) (x : C ⊕ S) (n ℓ : ℕ) (hlt : n < ℓ) :
    wordEvent (tossMass V s δ) n (scanFar G ψ s rev x ℓ) = 0 := by
  have h := scanFar_binomial G ψ s hs h1 δ hδ hsize rev x n ℓ
  rw [speedBin_eq_zero_of_lt _ _ _ _ _ hlt] at h
  exact h.antisymm (wordEvent_nonneg _ (tossMass_nonneg V s hs hδ hsize) _)

end
end IsingStability.Stopped
