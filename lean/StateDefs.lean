import PureSpectral
import Lemma43
import FlowBackward

/-!
# Density matrices and stationary states on a finite basis

States have trace one. Positivity and preservation of the full complex
trace follow directly from the finite GKLS representation.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {U : Type} [Fintype U]

def IsState (ρ : Block U) : Prop := psd ρ ∧ matrixTrace U ρ = 1

def StationaryState (D : EndBlock U) (ρ : Block U) : Prop :=
  IsState ρ ∧ ∀ t : ℝ, 0 ≤ t → EntryFlow.flow D t ρ = ρ

theorem state_hermitian {ρ : Block U} (hρ : IsState ρ) : ρ.IsHermitian := hρ.1.1

theorem state_exists (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] :
    ∃ ρ : Block U, IsState ρ := by
  let h : (1 : Block U).IsHermitian := Matrix.isHermitian_one
  let i : U := Classical.arbitrary U
  exact ⟨_, pureBlock_psd _, pureBlock_eigen_trace _ h i⟩

theorem isClosed_state (U : Type) [Fintype U] [DecidableEq U] :
    IsClosed {ρ : Block U | IsState ρ} := by
  have hc : Continuous (EntryFlow.encode (A := U)) := by
    unfold EntryFlow.encode
    exact continuous_pi fun i => continuous_apply_apply _ _
  have ht : Continuous (matrixTrace U) := (matrixTrace U).toContinuousLinearMap.continuous
  exact (EntryFlow.psd_closed.preimage hc).inter (isClosed_eq ht (continuous_const (y := (1:ℂ))))

theorem gkls_trace (D : EndBlock U) (hD : IsGKLS D) (t : ℝ) (M : Block U) :
    matrixTrace U (EntryFlow.flow D t M) = matrixTrace U M := by
  have hs : HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • matrixTrace U ((D ^ n) M))
      (matrixTrace U (EntryFlow.flow D t M)) := by
    simp only [matrixTrace_apply, Finset.smul_sum]
    exact hasSum_sum (f := fun i (n : ℕ) => (t^n / n.factorial : ℝ) • ((D ^ n) M i i))
      (fun i _ => EntryFlow.hasSum D t M i i)
  refine hs.unique ?_
  have he (n : ℕ) : (t^n / n.factorial : ℝ) • matrixTrace U ((D ^ n) M) =
      if n = 0 then matrixTrace U M else 0 := by
    cases n
    · simp
    · rw [pow_succ' D, mul_apply_eq_comp, hD.trace, smul_zero]
      simp
  simp only [he]
  exact hasSum_ite_eq 0 _

theorem state_flow (D : EndBlock U) (hD : IsGKLS D) (t : ℝ) (ht : 0 ≤ t)
    (ρ : Block U) (hρ : IsState ρ) : IsState (EntryFlow.flow D t ρ) :=
  ⟨hD.flow_pos t ht _ hρ.1, (gkls_trace D hD t ρ).trans hρ.2⟩

end
end IsingStability.Stopped
