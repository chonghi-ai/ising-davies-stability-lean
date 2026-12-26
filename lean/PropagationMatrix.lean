import TorusShell
import MatrixCone

/-!
# The common propagation matrix and its column sums

Every local term is indexed separately, even when several supports
coincide. The matrix uses the full family, independently of the cut.
Weights may be the local operator norms or nonnegative bounds for them.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

section Loads
variable {V I : Type} [Fintype I] (P : I → V → Prop) (w : I → ℝ)

/-- Total weight of all supports containing both sites. -/
def pairLoad (i j : V) : ℝ :=
  ∑ a, if P a i ∧ P a j then w a else 0

theorem pairLoad_nonneg (hw : ∀ a, 0 ≤ w a) (i j : V) : 0 ≤ pairLoad P w i j := by
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · exact hw a
  · exact le_rfl

theorem pairLoad_unit (i j : V) :
    pairLoad P (fun _ => 1) i j =
      ((Finset.univ.filter fun a => P a i ∧ P a j).card : ℝ) := by
  rw [pairLoad, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

variable [Fintype V]

def siteLoad (j : V) : ℝ :=
  ∑ a, if P a j then ((Finset.univ.filter (P a)).card : ℝ) * w a else 0

/-- Equation (1.4), expressed separately at each site. -/
def WeightBound (H : ℝ) : Prop := ∀ j, siteLoad P w j ≤ H

theorem pairLoad_column (j : V) : ∑ i, pairLoad P w i j = siteLoad P w j := by
  unfold pairLoad siteLoad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P a j
  · simp only [ha, and_true, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · simp [ha]

end Loads

variable {d L : ℕ}

def closedNbr (i : TorusSite d L) : Finset (TorusSite d L) :=
  insert i (torusNbr i)

theorem closedNbr_card (hL : 3 ≤ L) (i : TorusSite d L) :
    (closedNbr i).card = 2*d+1 := by
  rw [closedNbr, Finset.card_insert_of_notMem (torusNbr_loopless hL i), torusNbr_card hL]

theorem closedNbr_symm (i j : TorusSite d L) : i ∈ closedNbr j ↔ j ∈ closedNbr i := by
  rw [closedNbr, closedNbr, Finset.mem_insert, Finset.mem_insert]
  exact or_congr eq_comm (torusNbr_symm j i)

theorem closedNbr_column (hL : 3 ≤ L) (j : TorusSite d L) :
    ∑ i, pairLoad (fun a k => k ∈ closedNbr a) (fun _ => 1) i j =
      ((2*d+1 : ℕ) : ℝ)^2 := by
  rw [pairLoad_column, siteLoad]
  have he (i : TorusSite d L) [DecidablePred (fun k => k ∈ closedNbr i)] :
      (Finset.univ.filter fun k => k ∈ closedNbr i) = closedNbr i := by
    ext k
    simp
  simp only [he, closedNbr_card hL, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.univ.filter fun a => j ∈ closedNbr a) = closedNbr j := by
    ext i
    simp [closedNbr_symm j i]
  rw [hf, closedNbr_card hL, sq]

def propRate (d : ℕ) (κ H : ℝ) : ℝ :=
  2 * (2 + 2 * κ) * ((2*d+1 : ℕ) : ℝ)^2 + 2 * H

theorem propRate_nonneg (d : ℕ) (κ H : ℝ) (hk : 0 ≤ κ) (hH : 0 ≤ H) :
    0 ≤ propRate d κ H := by
  unfold propRate
  positivity

variable {I : Type} [Fintype I] (κ : ℝ) (P : I → TorusSite d L → Prop) (w : I → ℝ)

def propMatrix : Matrix (TorusSite d L) (TorusSite d L) ℝ :=
  Matrix.of fun i j => 2 * (2 + 2 * κ) *
    pairLoad (fun a k => k ∈ closedNbr a) (fun _ => 1) i j + 2 * pairLoad P w i j

theorem propMatrix_apply (i j : TorusSite d L) :
    propMatrix κ P w i j =
      2 * (2 + 2 * κ) *
        ((Finset.univ.filter fun a => i ∈ closedNbr a ∧ j ∈ closedNbr a).card : ℝ) +
      2 * ∑ a, if P a i ∧ P a j then w a else 0 := by
  rw [propMatrix, Matrix.of_apply, pairLoad_unit, pairLoad]
  congr 4
  ext a
  simp

theorem propMatrix_nonneg (hk : 0 ≤ κ) (hw : ∀ a, 0 ≤ w a) (i j : TorusSite d L) :
    0 ≤ propMatrix κ P w i j := by
  rw [propMatrix, Matrix.of_apply]
  exact add_nonneg
    (mul_nonneg (by positivity) (pairLoad_nonneg _ _ (fun _ => zero_le_one) _ _))
    (mul_nonneg (by norm_num) (pairLoad_nonneg P w hw i j))

theorem propMatrix_column_eq (hL : 3 ≤ L) (j : TorusSite d L) :
    ∑ i, propMatrix κ P w i j = propRate d κ (siteLoad P w j) := by
  simp only [propMatrix, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    closedNbr_column hL, pairLoad_column, propRate]

theorem propMatrix_column (hL : 3 ≤ L) (κ : ℝ) (P : I → TorusSite d L → Prop)
    (w : I → ℝ) (H : ℝ) (_hk : 0 ≤ κ) (_hw : ∀ a, 0 ≤ w a)
    (hb : WeightBound P w H) (j : TorusSite d L) :
    ∑ i, propMatrix κ P w i j ≤ propRate d κ H := by
  rw [propMatrix_column_eq κ P w hL, propRate, propRate]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb j) (by norm_num))

end
end IsingStability.Stopped
