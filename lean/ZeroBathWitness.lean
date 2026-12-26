import ZeroBathBoundFinite
import TraceSize

/-! # Pure state supported on the graph of chosen representatives -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype V] [DecidableEq V] (r : A → V)

def zeroBathVec (x : A × V) : ℂ := if r x.1 = x.2 then 1 else 0

def zeroBathState := (Fintype.card A:ℝ)⁻¹ • pureBlock (zeroBathVec r)

omit [Fintype A] [DecidableEq A] [Nonempty A] [Fintype V] in
theorem zeroBathVec_norm (a : A) (x : V) :
    zeroBathVec r (a,x) = if r a = x then 1 else 0 := rfl

omit [DecidableEq A] [Nonempty A] in
theorem zeroBathVec_trace :
    matrixTrace _ (pureBlock (zeroBathVec r)) = (Fintype.card A : ℂ) := by
  simp only [pureBlock_trace,Fintype.sum_prod_type,zeroBathVec_norm,apply_ite star,star_zero,star_one]
  simp

omit [DecidableEq A] in
theorem zeroBathState_state : IsState (zeroBathState r) := by
  refine ⟨psd_smul (by positivity : 0 ≤ (Fintype.card A:ℝ)⁻¹) (pureBlock_psd _),?_⟩
  rw [zeroBathState,map_smul,zeroBathVec_trace,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_cancel₀ (by positivity)]

omit [DecidableEq A] in
theorem zeroBathState_sq : zeroBathState r * zeroBathState r = zeroBathState r := by
  have he : dotProduct (zeroBathVec r) (star (zeroBathVec r)) = (Fintype.card A:ℂ) :=
    zeroBathVec_trace r
  have hu : (Fintype.card A : ℝ)⁻¹ • ((Fintype.card A : ℂ) • pureBlock (zeroBathVec r)) =
      pureBlock (zeroBathVec r) := by
    ext x y
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [zeroBathState,Matrix.smul_mul,Matrix.mul_smul,pureBlock,Matrix.vecMulVec_mul_vecMulVec,
    dotProduct_comm,he,Matrix.vecMulVec_smul]
  exact congrArg (fun M => (Fintype.card A:ℝ)⁻¹ • M) hu

omit [Fintype V] [DecidableEq A] [Nonempty A] in
theorem zeroBathState_apply (a b : A) (x y : V) :
    zeroBathState r (a,x) (b,y) =
      if r a = x then (if r b = y then (Fintype.card A:ℂ)⁻¹ else 0) else 0 := by
  simp only [zeroBathState,Matrix.smul_apply,pureBlock_apply,zeroBathVec_norm]
  split_ifs <;> simp [Complex.real_smul]

end
end IsingStability.Stopped
