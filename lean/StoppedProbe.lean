import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One common heat-bath mark

Scalar part of a single interior update in Section 4 of the stability paper.
The four coefficients are the interval lengths obtained by cutting the unit
interval at the two thresholds. True means spin +1. The input pair already
agrees on the shared layers. An update in the inner shared layer exits on
disagreement. This file handles neither the exterior matrix nor its evolution.
-/

set_option autoImplicit false
namespace IsingStability.Pilot
noncomputable section

/-- The first and second thresholds are p and q, respectively. -/
def markWeight (p q : ℝ) : Bool → Bool → ℝ
  | true, true => min p q
  | true, false => p - min p q
  | false, true => q - min p q
  | false, false => 1 - max p q

variable {p q : ℝ}

theorem markWeight_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (a b : Bool) : 0 ≤ markWeight p q a b := by
  cases a <;> cases b
  · exact sub_nonneg.mpr (max_le hp.2 hq.2)
  · exact sub_nonneg.mpr (min_le_right p q)
  · exact sub_nonneg.mpr (min_le_left p q)
  · exact le_min hp.1 hq.1

theorem markWeight_first (p q : ℝ) (a : Bool) :
    markWeight p q a true + markWeight p q a false = if a then p else 1 - p := by
  cases a <;> simp only [markWeight, Bool.false_eq_true, ↓reduceIte]
  · linarith [min_add_max p q]
  · ring

theorem markWeight_second (p q : ℝ) (b : Bool) :
    markWeight p q true b + markWeight p q false b = if b then q else 1 - q := by
  cases b <;> simp only [markWeight, Bool.false_eq_true, ↓reduceIte]
  · linarith [min_add_max p q]
  · ring

theorem markWeight_total (p q : ℝ) :
    (markWeight p q true true + markWeight p q true false) +
    (markWeight p q false true + markWeight p q false false) = 1 := by
  rw [markWeight_first, markWeight_first]
  simp

theorem markWeight_disagreement (p q : ℝ) :
    markWeight p q true false + markWeight p q false true = |p - q| := by
  simp only [markWeight]
  rcases le_total p q with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Weighted value of an arbitrary real test on the two updated spins. -/
def markEval (p q : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  markWeight p q true true * f true true + markWeight p q true false * f true false +
  markWeight p q false true * f false true + markWeight p q false false * f false false

theorem markEval_first (p q : ℝ) (g : Bool → ℝ) :
    markEval p q (fun a _ => g a) = p * g true + (1 - p) * g false := by
  have ht : markWeight p q true true + markWeight p q true false = p :=
    markWeight_first p q true
  have hf : markWeight p q false true + markWeight p q false false = 1 - p :=
    markWeight_first p q false
  calc
    _ = (markWeight p q true true + markWeight p q true false) * g true +
        (markWeight p q false true + markWeight p q false false) * g false := by
          unfold markEval
          ring
    _ = _ := by rw [ht, hf]

theorem markEval_second (p q : ℝ) (g : Bool → ℝ) :
    markEval p q (fun _ b => g b) = q * g true + (1 - q) * g false := by
  have ht : markWeight p q true true + markWeight p q false true = q :=
    markWeight_second p q true
  have hf : markWeight p q true false + markWeight p q false false = 1 - q :=
    markWeight_second p q false
  calc
    _ = (markWeight p q true true + markWeight p q false true) * g true +
        (markWeight p q true false + markWeight p q false false) * g false := by
          unfold markEval
          ring
    _ = _ := by rw [ht, hf]

def exitEval (shared : Bool) (p q : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  if shared then markWeight p q true false * f true false +
    markWeight p q false true * f false true else 0

def survivorEval (shared : Bool) (p q : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  if shared then markWeight p q true true * f true true +
    markWeight p q false false * f false false else markEval p q f

/-- All of the loss term of the generator belongs to the survivor part. -/
theorem single_update_split (shared : Bool) (p q old : ℝ) (f : Bool → Bool → ℝ) :
    markEval p q f - old = (survivorEval shared p q f - old) + exitEval shared p q f := by
  cases shared <;> simp [survivorEval, exitEval, markEval]
  ring

theorem exitEval_nonneg (shared : Bool) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {f : Bool → Bool → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    0 ≤ exitEval shared p q f := by
  cases shared
  · exact le_refl 0
  · exact add_nonneg (mul_nonneg (markWeight_nonneg hp hq _ _) (hf _ _))
      (mul_nonneg (markWeight_nonneg hp hq _ _) (hf _ _))

theorem single_update_exit_mass (shared : Bool) (p q : ℝ) :
    exitEval shared p q (fun _ _ => 1) = if shared then |p - q| else 0 := by
  simp [exitEval, markWeight_disagreement]

theorem single_update_balance (shared : Bool) (p q : ℝ) :
    survivorEval shared p q (fun _ _ => 1) + exitEval shared p q (fun _ _ => 1) = 1 := by
  have h := single_update_split shared p q 0 (fun _ _ => 1)
  simp only [sub_zero, markEval, mul_one] at h
  rw [← h, add_assoc (markWeight p q true true + markWeight p q true false)]
  exact markWeight_total p q

end
end IsingStability.Pilot
