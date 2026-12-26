import CenterTrace
import FlipVariational

/-!
# Common exterior states, pure states and the prescribed centre bit

The two input matrices in flipResponse differ only by the classical
flip. This file separates the variational argument from the concrete
generator. The upper estimate needs neither pinching nor Hermiticity.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (L : EndBlock (Basis3 C S E)) (T : ℝ) (c : C) (A : Block (Basis3 C S E))

def commonValues : Set ℝ :=
  {r | ∃ (η : Label C S) (ρ : Block (Spin E)), psd ρ ∧ matrixTrace _ ρ = 1 ∧
    flipResponse L T c η ρ A = r}

def pureValuesAt (b : Bool) : Set ℝ :=
  {r | ∃ (η : Label C S) (v : Spin E → ℂ), bit (.inl c) η = b ∧
    matrixTrace _ (pureBlock v) = 1 ∧ flipResponse L T c η (pureBlock v) A = r}

theorem pureValuesAt_subset (b : Bool) : pureValuesAt L T c A b ⊆ commonValues L T c A := by
  rintro _ ⟨η, v, _, ht, he⟩
  exact ⟨η, pureBlock v, pureBlock_psd v, ht, he⟩

theorem flipResponse_block (hL : IsGKLS L) (η : Label C S) (ρ : Block (Spin E)) :
    flipResponse L T c η ρ A =
      ‖matrixTrace _ (ρ * blockDiff (.inl c) (flowDual L T A) η)‖ := by
  rw [flipResponse_eq T c η ρ L hL, pack_atom_test, read_deltaX]

theorem flipResponse_swap (hL : IsGKLS L) (η : Label C S) (ρ : Block (Spin E)) :
    flipResponse L T c (flipAt (.inl c) η) ρ A = flipResponse L T c η ρ A := by
  rw [flipResponse_block L T c A hL, flipResponse_block L T c A hL,
    blockDiff_flip, Matrix.mul_neg, map_neg, norm_neg]

theorem flipResponse_upper (hL : IsGKLS L) (η : Label C S) (ρ : Block (Spin E))
    (hp : psd ρ) (ht : matrixTrace _ ρ = 1) :
    flipResponse L T c η ρ A ≤ xOsc (.inl c) (flowDual L T A) := by
  rw [flipResponse_eq T c η ρ L hL]
  exact pack_atom_bound _ η ρ hp ht

/-- The supremum is attained even on either half of the label space and
even when the exterior state is restricted to a rank-one projection. -/
structure CommonExteriorMax : Prop where
  allStates : IsGreatest (commonValues L T c A) (xOsc (.inl c) (flowDual L T A))
  pureAt : ∀ b, IsGreatest (pureValuesAt L T c A b) (xOsc (.inl c) (flowDual L T A))
  blocks : IsGreatest (Set.range fun η => ‖blockDiff (.inl c) (flowDual L T A) η‖)
    (xOsc (.inl c) (flowDual L T A))

theorem common_exterior_max (hL : IsGKLS L)
    (ha : blockPinch (flowDual L T A) = flowDual L T A)
    (hA : (flowDual L T A).IsHermitian) : CommonExteriorMax L T c A := by
  have hd : xOsc (.inl c) (flowDual L T A) ∈ upperBounds (commonValues L T c A) := by
    rintro _ ⟨η, ρ, hp, ht, rfl⟩
    exact flipResponse_upper L T c A hL η ρ hp ht
  have hm (b : Bool) : xOsc (.inl c) (flowDual L T A) ∈ pureValuesAt L T c A b := by
    obtain ⟨η, v, hb, ht, he⟩ := xOsc_pure_fixed_bit (.inl c) ha hA b
    exact ⟨η, v, hb, ht, (flipResponse_block L T c A hL η _).trans he⟩
  exact ⟨⟨pureValuesAt_subset L T c A false (hm false), hd⟩,
    fun b => ⟨hm b, fun _ hr => hd (pureValuesAt_subset L T c A b hr)⟩,
    xOsc_block_max _ ha⟩

variable {L T c A}

theorem CommonExteriorMax.pure_witness (hm : CommonExteriorMax L T c A) (b : Bool) :
    ∃ (η : Label C S) (v : Spin E → ℂ), bit (.inl c) η = b ∧
      psd (pureBlock v) ∧ matrixTrace _ (pureBlock v) = 1 ∧
      pureBlock v * pureBlock v = pureBlock v ∧
      flipResponse L T c η (pureBlock v) A = xOsc (.inl c) (flowDual L T A) := by
  obtain ⟨η, v, hb, ht, he⟩ := (hm.pureAt b).1
  exact ⟨η, v, hb, pureBlock_psd v, ht, pureBlock_idempotent v ht, he⟩

theorem CommonExteriorMax.pure_eq (hm : CommonExteriorMax L T c A) (b : Bool) :
    sSup (commonValues L T c A) = sSup (pureValuesAt L T c A b) :=
  hm.allStates.csSup_eq.trans (hm.pureAt b).csSup_eq.symm

theorem CommonExteriorMax.le_of_pure (hm : CommonExteriorMax L T c A) (b : Bool) (B : ℝ)
    (h : ∀ (η : Label C S) (v : Spin E → ℂ), bit (.inl c) η = b →
      matrixTrace _ (pureBlock v) = 1 → flipResponse L T c η (pureBlock v) A ≤ B) :
    xOsc (.inl c) (flowDual L T A) ≤ B := by
  obtain ⟨η, v, hb, ht, he⟩ := (hm.pureAt b).1
  exact he.ge.trans (h η v hb ht)

end
end IsingStability.Stopped
