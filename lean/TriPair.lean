import TriExpect

/-! # A trace identity, a centred Gram sum, and the flipped slices -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {V W : Type} [DecidableEq W] (p : V → W) (s : Finset W) (f : V ≃ V)

def turn (p : V → W) (f : V ≃ V) (H : Block V) : Block V :=
  Matrix.of fun i j => if p i = p j then H (f i) (f j) else 0

abbrev cen (p : V → W) (s : Finset W) (v : V → ℂ) (k : W) := fun x : V =>
  zeroBathWeight s (p x) k • v x

def rot (p : V → W) (f : V ≃ V) (v : V → ℂ) (k : W) := fun x : V =>
  if p x = k then v (f x) else 0

def delta (p : V → W) (s : Finset W) (f : V ≃ V) (a b : ℝ) (H : Block V) :=
  (1-a*(s.card : ℝ)⁻¹) • H - a • zeroBathRemainder p s H - b • turn p f H

theorem turn_gram (hp : ∀ x, p x ∈ s) (v : V → ℂ) :
    turn p f (pureBlock v) = ∑ k ∈ s, pureBlock (rot p f v k) := by
  ext i j
  simp only [turn, Matrix.of_apply,Matrix.sum_apply,pureBlock_apply,rot,ite_mul,zero_mul,
    Finset.sum_ite_eq,hp,↓reduceIte]
  by_cases h : p i = p j
  · simp [h]
  · simp [h,Ne.symm h]

theorem delta_neg (a b : ℝ) (H : Block V) :
    delta p s f a b (-H) = -delta p s f a b H := by
  have h : turn p f (-H) = -turn p f H := by
    ext i j
    simp [turn];split <;> simp
  have h' : zeroBathRemainder p s (-H) = -zeroBathRemainder p s H := by
    ext i j
    simp [zeroBathRemainder_apply]
  rw [delta,delta,h,h']
  module

variable [Fintype V]

theorem turn_trace (M : Block V) : matrixTrace V (turn p f M) = matrixTrace V M := by
  simp only [matrixTrace_apply,turn,Matrix.of_apply,↓reduceIte]
  exact Equiv.sum_comp f (fun x => M x x)

theorem turn_pair (hf : Function.Involutive f) (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (M H : Block V) :
    matrixTrace V (turn p f M * H) = matrixTrace V (M * turn p f H) := by
  simp only [matrixTrace_apply,Matrix.mul_apply,turn,Matrix.of_apply]
  refine (Equiv.sum_comp f _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  refine (Equiv.sum_comp f _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  simp [hf i, hf j, hl,eq_comm,ite_mul,mul_ite]

theorem delta_pair (hf : Function.Involutive f) (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (a b : ℝ) (M H : Block V) :
    matrixTrace V (delta p s f a b M * H) = matrixTrace V (M * delta p s f a b H) := by
  simp only [delta,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,map_sub,map_smul,
    zeroBathRemainder_pair,turn_pair p f hf hl]

theorem cen_mass (hp : ∀ x, p x ∈ s) (v : V → ℂ) :
    (∑ k ∈ s, mass (cen p s v k)) = (1-(s.card:ℝ)⁻¹)*mass v := by
  have h := zeroBathRemainder_trace p s (pureBlock v)
  rw [zeroBathRemainder_gram p s hp,map_sum] at h
  simpa only [Complex.re_sum,Complex.smul_re,smul_eq_mul,mass] using congrArg Complex.re h

theorem rot_mass (hp : ∀ x, p x ∈ s) (v : V → ℂ) :
    (∑ k ∈ s, mass (rot p f v k)) = mass v := by
  have h := turn_trace p f (pureBlock v)
  rw [turn_gram p s f hp,map_sum] at h
  simpa only [Complex.re_sum,mass] using congrArg Complex.re h

theorem delta_test (hp : ∀ x, p x ∈ s) (hf : Function.Involutive f)
    (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (a b : ℝ) (H : Block V) (v : V → ℂ) :
    test (delta p s f a b H) v =
      (1-a*(s.card : ℝ)⁻¹) * test H v +
      a * (∑ k ∈ s, test (-H) (cen p s v k)) + b * (∑ k ∈ s, test (-H) (rot p f v k)) := by
  simp only [test_neg,Finset.sum_neg_distrib]
  unfold test
  rw [← delta_pair p s f hf hl,delta,zeroBathRemainder_gram p s hp,turn_gram p s f hp]
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.sum_mul,map_sub,map_smul,map_sum,
    Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.re_sum]
  delta cen
  ring

end Triangle
end
end IsingStability.Stopped
