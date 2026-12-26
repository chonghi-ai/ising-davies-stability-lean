import ZeroBathBoundGram
import FlowContraction

/-! # A sharp contraction for the centred label map on arbitrary inputs -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V W : Type} [DecidableEq W] (p : V → W) (s : Finset W)

open scoped Matrix.Norms.L2Operator

theorem zeroBathWeight_symm (x y : W) : zeroBathWeight s x y = zeroBathWeight s y x := by
  simp [zeroBathWeight,eq_comm]

theorem zeroBathRemainder_lift (M : Block V) :
    hermitianLift (zeroBathRemainder p s M) =
      zeroBathRemainder (fun x : Bool × V => p x.2) s (hermitianLift M) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [hermitianLift,zeroBathRemainder_apply,
    zeroBathWeight_symm s (p j) (p i)]

theorem zeroBathRemainder_hermitian (M : Block V) (hm : M.IsHermitian) :
    (zeroBathRemainder p s M).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  rw [Matrix.conjTranspose_apply,zeroBathRemainder_apply,star_smul,
    star_trivial (zeroBathWeight s (p y) (p x)),zeroBathWeight_symm s (p y)]
  exact congrArg (fun z => zeroBathWeight s (p x) (p y) • z) (congrArg
    (fun N : Block V => N x y) hm.eq)

variable [Fintype V]

theorem zeroBathRemainder_trace (M : Block V) :
    matrixTrace V (zeroBathRemainder p s M) = (1-(s.card:ℝ)⁻¹) • matrixTrace V M := by
  simp [matrixTrace_apply,zeroBathRemainder_apply,zeroBathWeight,Finset.smul_sum]

theorem zeroBathRemainder_pair (M O : Block V) :
    matrixTrace V (zeroBathRemainder p s M * O) = matrixTrace V (M * zeroBathRemainder p s O) := by
  simp only [matrixTrace_apply,Matrix.mul_apply,zeroBathRemainder_apply,smul_mul_assoc,mul_smul_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [zeroBathWeight_symm s (p j) (p i)]

variable [DecidableEq V]

theorem zeroBathRemainder_norm (hp : ∀ x, p x ∈ s) (O : Block V) :
    ‖zeroBathRemainder p s O‖ ≤ (1 - (s.card:ℝ)⁻¹) * ‖O‖ := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    have hz (X : Block V) : X = 0 := by ext i; exact isEmptyElim i
    rw [hz (zeroBathRemainder _ _ _),hz O,norm_zero,mul_zero]
  | inr h =>
    rw [← hermitianLift_norm (zeroBathRemainder p s O),zeroBathRemainder_lift]
    let q := fun x : Bool × V => p x.2
    have hh := zeroBathRemainder_hermitian q s _ (hermitianLift_hermitian O)
    obtain ⟨v,hv,he⟩ := hermitian_pure_attains _ hh
    rw [← he,← zeroBathRemainder_pair]
    refine (psd_trace_mul_bound _ _ (zeroBathRemainder_psd q s (fun x => hp x.2) v)).trans_eq ?_
    rw [zeroBathRemainder_trace,hv,Complex.smul_re,smul_eq_mul,Complex.one_re,
      mul_one,hermitianLift_norm]

end
end IsingStability.Stopped
