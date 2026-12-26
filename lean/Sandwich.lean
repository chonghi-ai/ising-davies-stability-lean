import MatrixCone

/-!
# Positivity of a matrix sandwich

Evaluate the quadratic form on the vector pulled back by the adjoint.
No invertibility or unitarity of the matrix is assumed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

private theorem sum_pairs_comm {A : Type} [Fintype A] (f : A → A → A → A → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun p q : A × A => f p.1 p.2 q.1 q.2))

theorem psd_sandwich {A : Type} [Fintype A] (V : Matrix A A ℂ) {M : Matrix A A ℂ}
    (hm : psd M) : psd (V * M * V.conjTranspose) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hm.1, Matrix.mul_assoc]
  · intro v
    have h := hm.2 (fun k => ∑ i, star (V i k) * v i)
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [sum_pairs_comm]
    simp only [star_sum, star_mul, star_star, Finset.sum_mul] at h
    simp only [Finset.mul_sum, mul_assoc] at h
    exact h

end
end IsingStability.Stopped
