import Lemma44

/-!
# Schrödinger action of one balanced Davies site

The permutation f sends the output label to its input label. Spin flips
are involutions. Trace cancellation only uses bijectivity.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- The gain tests equality of both the incoming spin and its energy loss. -/
def siteOp {A : Type} [Fintype A] (f : A ≃ A) (spin : A → Bool)
    (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ) : Block A →ₗ[ℝ] Block A where
  toFun M := Matrix.of fun i j =>
    (if spin (f i) = spin (f j) ∧ ω (f i) = ω (f j) then r (ω (f i)) • M (f i) (f j) else 0) -
      ((r (ω i) + r (ω j)) / 2) • M i j -
      (if spin i = spin j then 0 else 2 * κ : ℝ) • M i j
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, smul_add]
    split <;> abel
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_sub]
    split <;> simp only [smul_zero, smul_comm a]

variable {A : Type} [Fintype A] (f : A ≃ A) (spin : A → Bool)
    (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)

theorem siteOp_apply (M : Block A) (i j : A) :
    siteOp f spin ω r κ M i j =
      (if spin (f i) = spin (f j) ∧ ω (f i) = ω (f j) then r (ω (f i)) • M (f i) (f j) else 0) -
      ((r (ω i) + r (ω j)) / 2) • M i j -
      (if spin i = spin j then 0 else 2 * κ : ℝ) • M i j := rfl

theorem siteOp_trace (M : Block A) : matrixTrace A (siteOp f spin ω r κ M) = 0 := by
  simp only [matrixTrace_apply, siteOp_apply, and_self, ↓reduceIte, add_self_div_two,
    zero_smul, sub_zero, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (f.sum_comp (fun i => r (ω i) • M i i))

end
end IsingStability.Stopped
