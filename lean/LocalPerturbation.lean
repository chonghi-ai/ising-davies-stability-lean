import ExteriorGKLS
import PhysicalSplit

/-!
# Retained perturbations with individual supports

The support of each retained term is a subset of the exterior E. Split
the spectator spins off first, tensor with their identity, then restore
the original indexing. No disjointness between different terms is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Relabel
variable {A B : Type} (e : A ≃ B)

/-- The same basis permutation in rows and columns. -/
def relabelBlock : Block A ≃ₗ[ℝ] Block B where
  toEquiv := Matrix.reindex e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabelBlock_apply (M : Block A) (i j : B) :
    relabelBlock e M i j = M (e.symm i) (e.symm j) := rfl

theorem relabelBlock_adjoint (M : Block A) :
    (relabelBlock e M).conjTranspose = relabelBlock e M.conjTranspose := rfl

def relabelOp (H : EndBlock A) : EndBlock B := (relabelBlock e).conj H

theorem relabelOp_apply (H : EndBlock A) (M : Block B) :
    relabelOp e H M = relabelBlock e (H ((relabelBlock e).symm M)) := rfl

variable [Fintype A] [Fintype B]

theorem relabelBlock_mul (M N : Block A) :
    relabelBlock e (M * N) = relabelBlock e M * relabelBlock e N := by
  apply Matrix.ext
  intro i j
  rw [relabelBlock_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro a
  simp only [relabelBlock_apply, Equiv.symm_apply_apply]

theorem relabelOp_dissipator (V : Block A) :
    relabelOp e (dissipator V) = dissipator (relabelBlock e V) := by
  apply LinearMap.ext
  intro M
  simp only [relabelOp_apply, dissipator_apply, relabelBlock_adjoint, map_sub, map_smul,
    map_add, relabelBlock_mul, LinearEquiv.apply_symm_apply]

theorem relabelOp_drift (V : Block A) :
    relabelOp e (drift V) = drift (relabelBlock e V) := by
  apply LinearMap.ext
  intro M
  simp only [relabelOp_apply, drift_apply, map_sub, relabelBlock_mul,
    LinearEquiv.apply_symm_apply]

theorem IsGKLS.relabel {H : EndBlock A} (h : IsGKLS H) : IsGKLS (relabelOp e H) := by
  induction h with
  | zero =>
    rw [relabelOp, map_zero]
    exact .zero
  | jump V =>
    rw [relabelOp_dissipator]
    exact .jump _
  | ham V hv =>
    rw [relabelOp_drift]
    exact .ham _ (by rw [relabelBlock_adjoint, hv, map_neg])
  | add _ _ h₁ h₂ =>
    rw [relabelOp, map_add]
    exact .add h₁ h₂
  | scale hr _ ih =>
    rw [relabelOp, map_smul]
    exact .scale hr ih

end Relabel

section Support
variable {E : Type} (P : E → Prop) [DecidablePred P]

/-- Restrict first to the complement and then to the actual support. -/
def supportSplit : Spin E ≃ Spin {e // ¬ P e} × Spin {e // P e} :=
  (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).trans (Equiv.prodComm _ _)

theorem supportSplit_apply (x : Spin E) :
    supportSplit P x = (fun i => x i.val, fun i => x i.val) := rfl

def onSupport (K : EndBlock (Spin {e // P e})) : EndBlock (Spin E) :=
  relabelOp (supportSplit P).symm (onExterior (S := {e // ¬ P e}) K)

/-- The spectator indices i and j need not coincide. -/
theorem onSupport_sector (K : EndBlock (Spin {e // P e})) (M : Block (Spin E))
    (i j : Spin {e // ¬ P e}) :
    exteriorSector i j (relabelBlock (supportSplit P) (onSupport P K M)) =
      K (exteriorSector i j (relabelBlock (supportSplit P) M)) := by
  have h : relabelBlock (supportSplit P) (onSupport P K M) =
      onExterior K (relabelBlock (supportSplit P) M) := by
    apply Matrix.ext
    intro x y
    rw [relabelBlock_apply, onSupport, relabelOp_apply, relabelBlock_apply]
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  rw [h]
  rfl

theorem onSupport_gkls [Fintype E] [DecidableEq E] {K : EndBlock (Spin {e // P e})}
    (hK : IsGKLS K) : IsGKLS (onSupport P K) :=
  (exterior_gkls {e // ¬ P e} hK).relabel (supportSplit P).symm

end Support

section Family
variable {I E : Type} [Fintype I] (ε : ℝ) (P : I → E → Prop) [∀ a, DecidablePred (P a)]
    (K : ∀ a, EndBlock (Spin {e // P a e}))

/-- Each summand has its own basis and acts trivially on its complement. -/
def localRetained : EndBlock (Spin E) :=
  retained ε (fun a => onSupport (P a) (K a))

theorem localRetained_gkls [Fintype E] [DecidableEq E] (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) : IsGKLS (localRetained ε P K) :=
  retained_gkls he (fun a => onSupport_gkls (P a) (hK a))

end Family


/-- Lemma 4.4 instantiated with heterogeneous local perturbations. -/
theorem local_marginals {C S E I : Type} [Fintype C] [Fintype S] [Fintype E] [Fintype I]
    [DecidableEq C] [DecidableEq S] [DecidableEq E] (g : ShellGraph C S E)
    (J h β κ ε : ℝ) (P : I → E → Prop) [∀ a, DecidablePred (P a)]
    (K : ∀ a, EndBlock (Spin {e // P a e})) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (y : Good (Spin C) (Spin S) → Block (Spin E)) :
    let H := localRetained ε P K
    let L := singleL g J h β κ H
    let D := commonD g J h β κ H
    let put := fun i : Inner g => writeSpin i.val
    let Q := jointGen (pBall g J h β) put D
    let out := exitMap (pBall g J h β) put D
    L (goodLeft (Spin C) (Spin S) (Block (Spin E)) y) = push Prod.fst (Q y) ∧
    L (goodRight (Spin C) (Spin S) (Block (Spin E)) y) = push Prod.snd (Q y) ∧
    (∑ x, matrixTrace (Spin E) (Q y x)) = 0 ∧
    ((∀ u, psd (y u)) → ∀ e, psd (out y e)) :=
  physical_marginals g J h β κ (localRetained ε P K) hk (localRetained_gkls ε P K he hK) y

end
end IsingStability.Stopped
