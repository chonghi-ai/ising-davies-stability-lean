import TorusOscillation
import NumericalRadius

set_option autoImplicit false
set_option pp.proofs false
open IsingStability.Stopped
open scoped Matrix.Norms.L2Operator

#print pureBlock
#print blockPinch
#print blockDiff
#print flipResponse
#print commonValues
#print pureValuesAt
#print CommonExteriorMax
#print CenterOscillationBounds
#check pack_opNorm_attains
#check hermitian_pure_attains
#check cutGen_pinch
#check cutDual_pinch
#check flowDual_hermitian
#check deltaX_pinched
#check pinched_norm_pure
#check xOsc_block_max
#check xOsc_pure_fixed_bit
#check flipResponse_block
#check flipResponse_upper
#check flipResponse_swap
#check cut_common_max
#check reduce_to_common_exterior
#check reduce_to_pure_exterior
#check CommonExteriorMax.pure_witness
#check CommonExteriorMax.pure_eq
#check CommonExteriorMax.le_of_pure
#check torus_reduce_to_common_exterior
#check coreWeight_uniform
#check torus_center_oscillation
#check nilShift_maximum
#check nilShift_norm

section Model
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
  (hk : 0 ≤ κ) (hK : IsGKLS K) (T : ℝ) (c : C)
  (O : Block (Basis3 C S E)) (hO : O.IsHermitian)

include hk hK hO
example :
    let L := cutGen g J h β κ K
    let A := pinchBall O
    xOsc (.inl c) (EntryFlow.flow (observableDual L) T A) ≤
      sSup (commonValues L T c A) :=
  (reduce_to_common_exterior g J h β κ K hk hK T c O hO).le

example :
    let L := cutGen g J h β κ K
    let A := pinchBall O
    sSup (pureValuesAt L T c A true) = sSup (pureValuesAt L T c A false) := by
  have hm := cut_common_max g J h β κ K hk hK T c O hO
  exact (hm.pure_eq true).symm.trans (hm.pure_eq false)

example (b : Bool) :
    let L := cutGen g J h β κ K
    let A := pinchBall O
    ∃ (η : Label C S) (v : Spin E → ℂ), bit (.inl c) η = b ∧
      matrixTrace _ (pureBlock v) = 1 ∧ flipResponse L T c η (pureBlock v) A =
        sSup (commonValues L T c A) := by
  have hm := cut_common_max g J h β κ K hk hK T c O hO
  obtain ⟨η,v,hb,ht,he⟩ := (hm.pureAt b).1
  exact ⟨η,v,hb,ht,he.trans hm.allStates.csSup_eq.symm⟩

example :
    let L := cutGen g J h β κ K
    xOsc (.inl c) (flowDual L 0 (pinchBall O)) = sSup (commonValues L 0 c (pinchBall O)) :=
  (cut_common_max g J h β κ K hk hK 0 c O hO).allStates.csSup_eq.symm

example (B : ℝ) (hb : ∀ η ρ, psd ρ → matrixTrace _ ρ = 1 →
    flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤ B) :
    xOsc (.inl c) (flowDual (cutGen g J h β κ K) T (pinchBall O)) ≤ B :=
  (cut_common_max g J h β κ K hk hK T c O hO).le_of_pure true B
    fun η v _ ht => hb η (pureBlock v) (pureBlock_psd v) ht
end Model

section Torus
variable (j : TorusSite 1 11)
    (O : Block (Basis3 (CoreAt (torusDepth j) 4) (LayersAt (torusDepth j) 4)
      (ExteriorAt (torusDepth j) 4))) (hO : O.IsHermitian)
#check torus_reduce_to_common_exterior (by decide : 3 ≤ 11) j 4 (by decide)
  1 0 0 0 0 (fun (_ : Empty) _ => False) (fun u => u.elim)
  le_rfl le_rfl (fun u => u.elim) (2 * Real.log 2) O hO
#check torus_center_oscillation (b := 13) (by decide : 0 < 1) j 4 (by decide)
  (by decide) (by decide) 1 0 0 0 0 (fun (_ : Empty) _ => False) (fun u => u.elim)
  (by norm_num) le_rfl le_rfl le_rfl (fun u => u.elim) (3/16) (by norm_num) O hO
end Torus


example (y : Fin 3 → Block (Fin 2)) :
    ∃ u, ‖packBlocks y‖ = ‖y u‖ ∧ ∀ z, ‖y z‖ ≤ ‖y u‖ :=
  pack_opNorm_attains y

example (y : Fin 3 → Block Empty) : ‖packBlocks y‖ = 0 := by
  obtain ⟨u,h,_⟩ := pack_opNorm_attains y
  have h0 : y u = 0 := by ext i; cases i
  rw [h,h0,norm_zero]

example (y : Empty → Block (Fin 2)) : ‖packBlocks y‖ = 0 :=
  le_antisymm (pack_opNorm_le y le_rfl fun a => a.elim) (norm_nonneg _)


example (M : Block (Fin 3)) (hm : M.IsHermitian) :
    ∃ v : Fin 3 → ℂ, psd (pureBlock v) ∧ matrixTrace _ (pureBlock v) = 1 ∧
      pureBlock v * pureBlock v = pureBlock v ∧ ‖matrixTrace _ (pureBlock v * M)‖ = ‖M‖ := by
  obtain ⟨v,ht,he⟩ := hermitian_pure_attains M hm
  exact ⟨v,pureBlock_psd v,ht,pureBlock_idempotent v ht,he⟩
example : ∃ v : Fin 2 → ℂ, matrixTrace _ (pureBlock v) = 1 ∧
    ‖matrixTrace _ (pureBlock v * (0 : Block (Fin 2)))‖ = 0 := by
  simpa only [norm_zero] using hermitian_pure_attains (0 : Block (Fin 2)) Matrix.isHermitian_zero

example :
    ¬ ∃ ρ : Block (Fin 2), psd ρ ∧ matrixTrace _ ρ = 1 ∧
      ‖matrixTrace _ (ρ * nilShift)‖ = ‖nilShift‖ := by
  rintro ⟨ρ,hρ,ht,he⟩
  exact (nilShift_gap ρ hρ ht).ne he

example :
    sSup {a : ℝ | ∃ ρ : Block (Fin 2), psd ρ ∧ matrixTrace _ ρ = 1 ∧
      ‖matrixTrace _ (ρ * nilShift)‖ = a} < ‖nilShift‖ := by
  rw [nilShift_maximum.csSup_eq, nilShift_norm]
  norm_num
