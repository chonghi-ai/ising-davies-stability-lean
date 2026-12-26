import ZeroBathExact

/-! # Flat pure states on any finite set of chosen coordinates -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

variable {I V : Type} [Fintype I] [Fintype V] (r : I → V) (hi : Function.Injective r)

def flatVector (v : V) : ℂ := if v ∈ Set.range r then 1 else 0

def flatState := (Fintype.card I : ℝ)⁻¹ • pureBlock (flatVector r)

omit [Fintype V] in
theorem flatState_entry (u v : V) :
    flatState r u v = if u ∈ Set.range r then
      (if v ∈ Set.range r then (Fintype.card I:ℂ)⁻¹ else 0) else 0 := by
  simp only [flatState,Matrix.smul_apply,pureBlock_apply,flatVector]
  split_ifs <;> simp [Complex.real_smul]

omit [Fintype V] in
theorem flatState_at (j k : I) : flatState r (r j) (r k) = (Fintype.card I:ℂ)⁻¹ := by
  rw [flatState_entry,ite_eq_left ⟨j,rfl⟩,ite_eq_left ⟨k,rfl⟩]

include hi

theorem flatVector_trace :
    matrixTrace _ (pureBlock (flatVector r)) = (Fintype.card I : ℂ) := by
  have h : (∑ _ : I, (1:ℂ)) = ∑ v, flatVector r v * star (flatVector r v) := by
    apply Fintype.sum_of_injective r hi
    · intro v hv
      simp [flatVector,hv]
    intro j
    simp [flatVector]
  simpa [matrixTrace_apply,pureBlock_apply] using h.symm

theorem flatState_pair (O : Block V) :
    matrixTrace _ (O * flatState r) =
      ∑ j, ∑ k, O (r j) (r k) * (Fintype.card I:ℂ)⁻¹ := by
  rw [matrixTrace_apply]
  symm
  apply Fintype.sum_of_injective r hi
  · intro v hv
    simp [Matrix.mul_apply,flatState_entry,hv]
  intro j
  rw [Matrix.mul_apply]
  apply Fintype.sum_of_injective r hi
  · intro v hv
    simp [flatState_entry,hv]
  intro k
  rw [flatState_at]

variable [Nonempty I]

theorem flatState_state : IsState (flatState r) := by
  refine ⟨psd_smul (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹) (pureBlock_psd _),?_⟩
  rw [flatState,map_smul,flatVector_trace r hi,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_cancel₀ (by positivity)]

theorem flatState_proj : flatState r * flatState r = flatState r := by
  have he : dotProduct (flatVector r) (star (flatVector r)) = (Fintype.card I:ℂ) :=
    flatVector_trace r hi
  have hu : (Fintype.card I : ℝ)⁻¹ • ((Fintype.card I : ℂ) • pureBlock (flatVector r)) =
      pureBlock (flatVector r) := by
    ext x y
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [flatState,Matrix.smul_mul,Matrix.mul_smul,pureBlock,Matrix.vecMulVec_mul_vecMulVec,
    dotProduct_comm,he,Matrix.vecMulVec_smul]
  exact congrArg (fun M => (Fintype.card I:ℝ)⁻¹ • M) hu

end
end IsingStability.Stopped
