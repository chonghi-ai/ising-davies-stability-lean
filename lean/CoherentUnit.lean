import PureTransverse
import HeatDistance
import DephasingExample

/-! # Matrix units and the two boundary sectors

Transition amplitudes keep their full gain on a pair of equal spin and frequency.
The half-sum of the two diagonal ensembles is the reference for both parities.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U]

theorem matched_site_unit (f : U ≃ U) (hf : Function.Involutive f)
    (spin : U → Bool) (ω : U → ℝ) (r : ℝ → ℝ) (x y : U)
    (hs : spin x = spin y) (he : ω x = ω y) :
    siteOp f spin ω r 0 (Matrix.single x y 1) =
      r (ω x) • (Matrix.single (f x) (f y) 1 - Matrix.single x y 1) := by
  ext i j
  have hg : (if spin (f i) = spin (f j) ∧ ω (f i) = ω (f j)
      then r (ω (f i)) • Matrix.single x y (1:ℂ) (f i) (f j) else 0) =
      r (ω x) • Matrix.single (f x) (f y) (1:ℂ) i j := by
    by_cases hi : x = f i ∧ y = f j
    · obtain ⟨rfl,rfl⟩ := hi
      simp only [hs,he,and_self,↓reduceIte,hf i,hf j,Matrix.single_apply_same]
    · have hn : ¬(f x = i ∧ f y = j) := fun h => hi ⟨hf.eq_iff.mp h.1,hf.eq_iff.mp h.2⟩
      simp [hi,hn]
  have hl : ((r (ω i) + r (ω j)) / 2) • Matrix.single x y (1:ℂ) i j =
      r (ω x) • Matrix.single x y (1:ℂ) i j := by
    by_cases hi : x = i ∧ y = j
    · obtain ⟨rfl,rfl⟩ := hi
      rw [he,add_self_div_two]
    · simp [hi]
  rw [siteOp_apply,hg,hl]
  simp [smul_sub]

theorem paired_unit_right (f : U ≃ U) (x y : U) :
    Matrix.single x y (1:ℂ) * pauliX f = Matrix.single x (f y) (1:ℂ) := by
  ext i j
  by_cases h : i = x
  · subst i
    simp [Matrix.single_apply,pauliX,rowFlip]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

theorem paired_unit_left (f : U ≃ U) (hf : Function.Involutive f) (x y : U) :
    pauliX f * Matrix.single x y (1:ℂ) = Matrix.single (f x) y (1:ℂ) := by
  ext i j
  by_cases h : j = y
  · subst j
    simp only [Matrix.mul_single_apply_same,Matrix.single_apply,hf.eq_iff (x := x) (y := i),pauliX,rowFlip,Matrix.of_apply,mul_one,and_true,eq_comm (a := x) (b := f i)]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

omit [Fintype U] in
theorem paired_unit_pinch (x y : U) :
    DephasingExample.pinch U (Matrix.single x y (1:ℂ)) =
      if x = y then Matrix.single x y 1 else 0 := by
  rw [DephasingExample.pinch_apply]
  split <;> ext i j <;> simp only [Matrix.diagonal_apply,Matrix.diag_apply,Matrix.single_apply,Matrix.zero_apply] <;> grind

variable {X : Type} [Fintype X] (p : X → ℝ) (u v : X → U)

def pairedEnsemble : Block U := ∑ x, p x • Matrix.single (u x) (v x) 1

theorem pairedEnsemble_state (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) :
    IsState (pairedEnsemble p u u) := by
  classical
  constructor
  · unfold pairedEnsemble
    induction (Finset.univ : Finset X) using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact psd_zero
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact psd_add (psd_smul (hp x) (heat_point_state (u x)).1) ih
  · simp only [pairedEnsemble,map_sum,map_smul,(heat_point_state _).2,
      ← Finset.sum_smul,hn,one_smul]

omit [Fintype U] in
theorem pairedEnsemble_pinch (h : ∀ x, u x ≠ v x) :
    DephasingExample.pinch U (pairedEnsemble p u v) = 0 := by
  simp only [pairedEnsemble,map_sum,map_smul,paired_unit_pinch,h,↓reduceIte,smul_zero,Finset.sum_const_zero]

omit [Fintype U] in
theorem pairedEnsemble_self_pinch :
    DephasingExample.pinch U (pairedEnsemble p u u) = pairedEnsemble p u u := by
  simp only [pairedEnsemble,map_sum,map_smul,paired_unit_pinch,↓reduceIte]

theorem pairedEnsemble_trace (h : ∀ x, u x ≠ v x) :
    matrixTrace U (pairedEnsemble p u v) = 0 := by
  rw [pairedEnsemble,map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [matrixTrace_apply, Matrix.single_apply, ite_and, (h x).symm]


end
end IsingStability.Stopped

