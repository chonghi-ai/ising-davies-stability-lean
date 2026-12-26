import PinchTrace
import PackOpNorm
import PureSpectral

/-!
# A variational principle with a pure exterior witness

For a pinched Hermitian matrix the full operator norm is already
attained by one classical label and a single unit vector on the exterior.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

theorem pack_atom_bound (A : Block (U × W)) (u : U) (ρ : Block W)
    (hp : psd ρ) (ht : matrixTrace _ ρ = 1) :
    ‖matrixTrace _ (packBlocks (atom u ρ) * A)‖ ≤ ‖A‖ := by
  have h := psd_trace_mul_bound _ A (pack_psd (atom_pos (psd_cone W) hp u))
  rw [pack_trace, ← total_apply, total_atom, ht, Complex.one_re, one_mul] at h
  exact h

theorem pinched_norm_max [Nonempty U] (A : Block (U × W)) (ha : blockPinch A = A) :
    IsGreatest (Set.range fun u => ‖readBlocks A u‖) ‖A‖ := by
  obtain ⟨u, hu, h⟩ := pack_opNorm_attains (readBlocks A)
  change ‖blockPinch A‖ = _ at hu
  rw [ha] at hu
  refine ⟨⟨u,hu.symm⟩,?_⟩
  rintro _ ⟨z, rfl⟩
  exact (h z).trans_eq hu.symm

theorem pinched_norm_pure [Nonempty U] [Nonempty W] (A : Block (U × W))
    (ha : blockPinch A = A) (hA : A.IsHermitian) :
    ∃ (u : U) (v : W → ℂ), matrixTrace _ (pureBlock v) = 1 ∧
      ‖matrixTrace _ (packBlocks (atom u (pureBlock v)) * A)‖ = ‖A‖ := by
  obtain ⟨u, hu⟩ := (pinched_norm_max A ha).1
  obtain ⟨v, ht, hv⟩ := hermitian_pure_attains _ (readBlocks_hermitian hA u)
  exact ⟨u, v, ht, by rw [pack_atom_test, hv]; exact hu⟩

end
end IsingStability.Stopped
