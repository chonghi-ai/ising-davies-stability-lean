import CommonSite
import BlockChart

/-!
# Commutation with the shared-spin dephasing projection

Each Pauli Z conjugation is a sign change on matrix entries. Its half average
with the identity deletes the entries linking opposite spins at that site.
Iterating on a finite set shows that any real-linear map commuting with all
these conjugations commutes with the associated dephasing projection.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {S W : Type}

/-- Keep precisely those entries whose two classical labels agree on A. -/
def dephaseOn (A : Finset S) : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W) where
  toFun M := Matrix.of fun i j => if ∀ l ∈ A, i.1 l = j.1 l then M i j else 0
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

theorem dephaseOn_apply (A : Finset S) (M : Block (Spin S × W)) (i j : Spin S × W) :
    dephaseOn A M i j = if ∀ l ∈ A, i.1 l = j.1 l then M i j else 0 := rfl

theorem dephaseOn_empty (M : Block (Spin S × W)) : dephaseOn ∅ M = M := by
  ext i j
  simp [dephaseOn_apply]

theorem dephaseOn_insert [DecidableEq S] (l : S) (A : Finset S) (M : Block (Spin S × W)) :
    dephaseOn (insert l A) M = (2 : ℝ)⁻¹ • (dephaseOn A M + zConj l (dephaseOn A M)) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.add_apply, zConj_apply]
  by_cases h : i.1 l = j.1 l
  · rw [ite_eq_left h, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    simp [dephaseOn_apply, h]
  · rw [ite_eq_right h, add_neg_cancel, smul_zero]
    simp [dephaseOn_apply, h]

variable (H : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W))
  (hz : ∀ l M, H (zConj l M) = zConj l (H M))

include hz in
theorem dephaseOn_commute (A : Finset S) (M : Block (Spin S × W)) :
    H (dephaseOn A M) = dephaseOn A (H M) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [dephaseOn_empty, dephaseOn_empty]
  | insert l A _ ih =>
    rw [dephaseOn_insert, dephaseOn_insert, map_smul, map_add, hz, ih]

variable [Fintype S]

theorem dephaseOn_univ (M : Block (Spin S × W)) :
    dephaseOn Finset.univ M = packBlocks (readBlocks M) := by
  ext i j
  rw [dephaseOn_apply, packBlocks_apply, readBlocks_apply]
  simp only [Finset.mem_univ, forall_const, ← funext_iff]
  split
  next h => exact congrArg (M i) (Prod.ext h.symm rfl : j = (i.1, j.2))
  next => rfl

include hz in
theorem zInvariant_commute (M : Block (Spin S × W)) :
    H (packBlocks (readBlocks M)) = packBlocks (readBlocks (H M)) := by
  rw [← dephaseOn_univ, ← dephaseOn_univ, dephaseOn_commute H hz]

include hz in
/-- Lemma 4.3(b). An input in the packed subspace has packed output. -/
theorem zInvariant_pack (y : Spin S → Block W) :
    H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))) := by
  have h := zInvariant_commute H hz (packBlocks y)
  rw [read_pack] at h
  exact h

end
end IsingStability.Stopped
