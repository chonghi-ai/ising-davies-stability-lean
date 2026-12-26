import PhysicalSplit
import DualHermitian
import PureSpectral
import PackOpNorm

/-!
# Contractivity on arbitrary observables

Amplification by a two-dimensional ancillary system converts a general
operator into a Hermitian off-diagonal matrix of the same norm. A positive
trace-preserving flow bounds every pure-state expectation of this matrix.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {A V : Type}

def hermitianLift (O : Block V) : Block (Bool × V) :=
  Matrix.of fun i j => if i.1 = j.1 then 0 else
    if i.1 then O.conjTranspose i.2 j.2 else O i.2 j.2

theorem hermitianLift_hermitian (O : Block V) : (hermitianLift O).IsHermitian := by
  apply Matrix.ext
  rintro ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [hermitianLift]

theorem hermitianLift_sq [Fintype V] (O : Block V) :
    hermitianLift O * hermitianLift O =
      packBlocks (fun a : Bool => if a then O.conjTranspose * O else O * O.conjTranspose) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
    hermitianLift, packBlocks_apply]

variable [Fintype V] [DecidableEq V]

theorem hermitianLift_norm (O : Block V) : ‖hermitianLift O‖ = ‖O‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose,
    (hermitianLift_hermitian O).eq, hermitianLift_sq]
  have hl : ‖O.conjTranspose * O‖ = ‖O‖ * ‖O‖ := CStarRing.norm_star_mul_self (x := O)
  have hr : ‖O * O.conjTranspose‖ = ‖O‖ * ‖O‖ := CStarRing.norm_self_mul_star (x := O)
  refine le_antisymm (pack_opNorm_le _ (by positivity) ?_) ?_
  · intro a
    cases a
    · exact hr.le
    · exact hl.le
  · rw [← hl]
    exact le_pack_opNorm (fun a : Bool => if a then O.conjTranspose * O else O * O.conjTranspose) true

omit [DecidableEq V] in
theorem matrixTrace_amp_pair [Fintype A] (M O : Block (A × V)) :
    matrixTrace _ (M * O) = ∑ a, ∑ b, matrixTrace V (ampBlock a b M * ampBlock b a O) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type, ampBlock_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

theorem flowDual_amp (A : Type) [Fintype A] [DecidableEq A] (D : EndBlock V)
    (hD : IsGKLS D) (t : ℝ) (O : Block (A × V)) :
    flowDual (ampGen A D) t O = amp A (flowDual D t) O := by
  apply flowDual_unique _ (hD.ampGen A)
  intro M
  rw [← amp_flow, matrixTrace_amp_pair, matrixTrace_amp_pair]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact trace_flow_dual_real D hD t (ampBlock a b M) (ampBlock b a O)

theorem flowDual_hermitianLift (D : EndBlock V) (hD : IsGKLS D) (t : ℝ) (O : Block V) :
    flowDual (ampGen Bool D) t (hermitianLift O) = hermitianLift (flowDual D t O) := by
  rw [flowDual_amp _ _ hD]
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [amp_apply]
  cases a <;> cases b
  · change flowDual D t 0 i j = 0
    rw [map_zero]; rfl
  · rfl
  · exact congrArg (fun M : Block V => M i j) (flowDual_conjTranspose D hD t O).symm
  · change flowDual D t 0 i j = 0
    rw [map_zero]; rfl

theorem flow_contraction (D : EndBlock V) (hD : IsGKLS D) (t : ℝ) (ht : 0 ≤ t)
    (O : Block V) : ‖EntryFlow.flow (observableDual D) t O‖ ≤ ‖O‖ := by
  cases isEmpty_or_nonempty V with
  | inl he =>
    have hz : EntryFlow.flow (observableDual D) t O = 0 := by ext i; exact isEmptyElim i
    rw [hz, norm_zero]
    exact norm_nonneg _
  | inr hn =>
    rw [← flowDual_eq_exp D hD, ← hermitianLift_norm (flowDual D t O),
      ← flowDual_hermitianLift D hD]
    have hg := hD.ampGen Bool
    have hh := flowDual_hermitian _ hg t _ (hermitianLift_hermitian O)
    obtain ⟨v,hv,he⟩ := hermitian_pure_attains _ hh
    rw [← he, ← trace_flow_dual_real _ hg]
    have hp := matrixFlow_pos _ hg.positiveStep t ht _ (pureBlock_psd v)
    refine (psd_trace_mul_bound _ _ hp).trans ?_
    rw [fullExp_trace _ _ (canonical_fullExp _) hg.trace t ht, hv,
      Complex.one_re, one_mul, hermitianLift_norm]

end
end IsingStability.Stopped
