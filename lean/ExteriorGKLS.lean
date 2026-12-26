import CommonSite
import BlockChart
import GKLS

/-!
# Extending exterior GKLS generators

Tensor each jump and skew-Hermitian drift with the identity on the shared
spins. The identities below hold on every sector (s,t), including coherences
between different shared labels. They require no positivity of the input.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {W : Type}

/-- The matrix I ⊗ V, with the spin register ordered first. -/
def exteriorMatrix (S : Type) [Fintype S] (V : Block W) : Block (Spin S × W) :=
  packBlocks (fun _ => V)

variable {S : Type} [Fintype S]

theorem exteriorMatrix_apply (V : Block W) (i j : Spin S × W) :
    exteriorMatrix S V i j = if i.1 = j.1 then V i.2 j.2 else 0 := rfl

theorem exteriorMatrix_adjoint (S : Type) [Fintype S] (V : Block W) :
    (exteriorMatrix S V).conjTranspose = exteriorMatrix S V.conjTranspose := by
  ext i j
  rw [Matrix.conjTranspose_apply, exteriorMatrix_apply, exteriorMatrix_apply,
    Matrix.conjTranspose_apply]
  simp [eq_comm (a := j.1), apply_ite star]

theorem exteriorMatrix_neg (S : Type) [Fintype S] (V : Block W) :
    exteriorMatrix S (-V) = -exteriorMatrix S V :=
  map_neg packBlocks (fun _ => V)

variable [DecidableEq S] [Fintype W]

theorem exteriorSector_mul_left (s t : Spin S) (V : Block W) (M : Block (Spin S × W)) :
    exteriorSector s t (exteriorMatrix S V * M) = V * exteriorSector s t M := by
  ext i j
  simp [exteriorSector_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    exteriorMatrix_apply, ite_mul]

theorem exteriorSector_mul_right (s t : Spin S) (V : Block W) (M : Block (Spin S × W)) :
    exteriorSector s t (M * exteriorMatrix S V) = exteriorSector s t M * V := by
  ext i j
  simp [exteriorSector_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    exteriorMatrix_apply, mul_ite]

theorem exteriorMatrix_mul (S : Type) [Fintype S] [DecidableEq S] (V U : Block W) :
    exteriorMatrix S V * exteriorMatrix S U = exteriorMatrix S (V * U) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  change exteriorSector s t (exteriorMatrix S V * exteriorMatrix S U) i j = _
  rw [exteriorSector_mul_left]
  by_cases h : s = t <;>
    simp [Matrix.mul_apply, exteriorMatrix_apply, exteriorSector_apply, h]

omit [Fintype S] [DecidableEq S] [Fintype W] in
private theorem onExterior_eq (K : Block W →ₗ[ℝ] Block W)
    (L : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W))
    (h : ∀ s t M, exteriorSector s t (L M) = K (exteriorSector s t M)) :
    onExterior K = L := by
  ext M i j
  exact congrArg (fun N : Block W => N i.2 j.2) (h i.1 j.1 M).symm

theorem onExterior_dissipator (S : Type) [Fintype S] [DecidableEq S] (V : Block W) :
    onExterior (S := S) (dissipator V) = dissipator (exteriorMatrix S V) := by
  apply onExterior_eq
  intro s t M
  rw [dissipator_apply, exteriorMatrix_adjoint, exteriorMatrix_mul,
    map_sub, map_smul, map_add, exteriorSector_mul_right, exteriorSector_mul_left,
    exteriorSector_mul_left, exteriorSector_mul_right, dissipator_apply]

theorem onExterior_drift (S : Type) [Fintype S] [DecidableEq S] (B : Block W) :
    onExterior (S := S) (drift B) = drift (exteriorMatrix S B) := by
  apply onExterior_eq
  intro s t M
  rw [drift_apply, map_sub, exteriorSector_mul_left, exteriorSector_mul_right, drift_apply]

/-- Lemma 4.3(b). A generator on exterior matrices acts as a GKLS generator
on the entire shared-register and exterior algebra. -/
theorem exterior_gkls (S : Type) [Fintype S] [DecidableEq S]
    {K : Block W →ₗ[ℝ] Block W} (h : IsGKLS K) : IsGKLS (onExterior (S := S) K) := by
  induction h with
  | zero => exact .zero
  | jump V =>
    rw [onExterior_dissipator]
    exact .jump _
  | ham B hB =>
    rw [onExterior_drift]
    exact .ham _ (by rw [exteriorMatrix_adjoint, hB, exteriorMatrix_neg])
  | add _ _ ihG ihH => exact .add ihG ihH
  | scale hr _ ih => exact .scale hr ih

end
end IsingStability.Stopped
