import GKLS
import CommonSite

/-!
# Heisenberg dual of a finite-dimensional Schrödinger generator

The pairing is the full complex trace tr(M O), with no conjugation.
The common generator acts on the shared labels and the exterior.
Conjugation by a shared spin Z is self-dual for this pairing.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A]

theorem matrixTrace_csmul (c : ℂ) (M : Block A) :
    matrixTrace A (c • M) = c • matrixTrace A M := by
  simp only [matrixTrace_apply, Matrix.smul_apply, Finset.smul_sum]

/-- Complex homogeneity follows from the GKLS representation. -/
theorem IsGKLS.map_csmul {H : Block A →ₗ[ℝ] Block A} (hg : IsGKLS H) (c : ℂ) (M : Block A) :
    H (c • M) = c • H M := by
  induction hg with
  | zero => simp
  | jump V =>
    simp only [dissipator_apply, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
      smul_comm c]
  | ham B _ =>
    simp only [drift_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  | add _ _ ihG ihH => simp only [LinearMap.add_apply, ihG, ihH, smul_add]
  | scale _ _ ih => simp only [LinearMap.smul_apply, ih, smul_comm c]

variable [DecidableEq A]

theorem block_decompose (M : Block A) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := by
  apply Matrix.ext
  intro u v
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

theorem matrixTrace_single_mul (i j : A) (O : Block A) :
    matrixTrace A (Matrix.single i j (1 : ℂ) * O) = O j i := by
  simp [matrixTrace_apply, Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

theorem matrixTrace_separates {P Q : Block A}
    (h : ∀ M, matrixTrace A (M * P) = matrixTrace A (M * Q)) : P = Q := by
  apply Matrix.ext
  intro i j
  simpa only [matrixTrace_single_mul] using h (Matrix.single j i 1)

/-- Define the matrix entries using the transposed matrix units.
The full duality identity below uses complex linearity of the generator. -/
def observableDual (H : Block A →ₗ[ℝ] Block A) : Block A →ₗ[ℝ] Block A where
  toFun O := Matrix.of fun i j => matrixTrace A (H (Matrix.single j i 1) * O)
  map_add' O P := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, map_add]
  map_smul' c O := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, map_smul, RingHom.id_apply]

theorem observableDual_apply (H : Block A →ₗ[ℝ] Block A) (O : Block A) (i j : A) :
    observableDual H O i j = matrixTrace A (H (Matrix.single j i 1) * O) := rfl

theorem observableDual_trace (H : Block A →ₗ[ℝ] Block A) (hg : IsGKLS H) (M O : Block A) :
    matrixTrace A (H M * O) = matrixTrace A (M * observableDual H O) := by
  rw [block_decompose M]
  simp only [map_sum, Matrix.sum_mul, hg.map_csmul, Matrix.smul_mul, matrixTrace_csmul,
    matrixTrace_single_mul, observableDual_apply]

theorem observableDual_unique (H : Block A →ₗ[ℝ] Block A) (hg : IsGKLS H) (O P : Block A)
    (h : ∀ M, matrixTrace A (H M * O) = matrixTrace A (M * P)) :
    observableDual H O = P :=
  matrixTrace_separates fun M => (observableDual_trace H hg M O).symm.trans (h M)

theorem observableDual_one (H : Block A →ₗ[ℝ] Block A) (hg : IsGKLS H) :
    observableDual H 1 = 0 := by
  apply observableDual_unique H hg
  intro M
  rw [Matrix.mul_one, Matrix.mul_zero, map_zero, hg.trace]

theorem observableDual_site (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i) (O : Block A) :
    observableDual (siteOp f spin ω r κ) O = heisenbergSite f spin ω r κ O := by
  apply Matrix.ext
  intro i j
  rw [observableDual_apply, siteOp_trace_dual f spin ω r κ hf hs, matrixTrace_single_mul]

variable {S W : Type} [Fintype S] [DecidableEq S] [Fintype W]

theorem zConj_trace (l : S) (M O : Block (Spin S × W)) :
    matrixTrace _ (zConj l M * O) = matrixTrace _ (M * zConj l O) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, zConj_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : i.1 l = j.1 l
  · simp [h]
  · simp [h, Ne.symm h]

theorem observableDual_z [DecidableEq W]
    (H : Block (Spin S × W) →ₗ[ℝ] Block (Spin S × W)) (hg : IsGKLS H)
    (hz : ∀ l M, H (zConj l M) = zConj l (H M)) (l : S) (M : Block (Spin S × W)) :
    observableDual H (zConj l M) = zConj l (observableDual H M) := by
  apply observableDual_unique H hg
  intro N
  rw [← zConj_trace, ← hz, observableDual_trace H hg, zConj_trace]

end
end IsingStability.Stopped
