import TorusPerturbation
import PropagationMatrix
import LiveCoefficient

/-!
# Exact count of centres affected by each local perturbation

For a fixed support all its radius-R balls are unioned before counting.
Overlaps cost nothing in the resulting coefficient. One may then use the
translation-invariant ball volume, or the box volume in the manuscript.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Classical
noncomputable section

variable {d L : ℕ} (R : ℕ)

def switchCenters (p : TorusSite d L → Prop) [DecidablePred p] :=
  (Finset.univ.filter p).biUnion (fun k => geoBall k R)

theorem switchCenters_card (p : TorusSite d L → Prop) [DecidablePred p]
    (V : ℝ) (hv : ∀ k : TorusSite d L, ((geoBall k R).card : ℝ) ≤ V) :
    ((switchCenters R p).card : ℝ) ≤ ((Finset.univ.filter p).card : ℝ) * V := by
  unfold switchCenters
  have h := Finset.card_biUnion_le (s := Finset.univ.filter p) (t := fun k => geoBall k R)
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun k _ => hv k

variable {A : Type} [Fintype A] (P : A → TorusSite d L → Prop) [∀ a, DecidablePred (P a)]

theorem mem_switchCenters (a : A) (j : TorusSite d L) :
    j ∈ switchCenters R (P a) ↔ a ∉ outsideTerms j R P := by
  simp only [switchCenters, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_outsideTerms]
  constructor
  · rintro ⟨k,hk,hj⟩ ho
    exact ho k ((geoBall_symm _ _ _).mp hj) hk
  · intro hn
    by_contra h
    exact hn fun k hk hp => h ⟨k, hp, (geoBall_symm _ _ _).mp hk⟩

/-- Exact weighted number of lost terms, distinguished by their original indices. -/
def switchLoad (w : A → ℝ) (l : TorusSite d L) : ℝ :=
  ∑ a, if P a l then ((switchCenters R (P a)).card : ℝ) * w a else 0

theorem switchLoad_le (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (V : ℝ) (hv : ∀ k : TorusSite d L, ((geoBall k R).card : ℝ) ≤ V)
    (l : TorusSite d L) :
    switchLoad R P w l ≤ siteLoad P w l * V := by
  unfold switchLoad siteLoad
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : P a l
  · simp only [ha, ite_true]
    rw [mul_right_comm _ (w a) V]
    convert mul_le_mul_of_nonneg_right (switchCenters_card R (P a) V hv) (hw a) using 1
    congr 5
  · simp [ha]

theorem switch_count [DecidableEq A] (w : A → ℝ) (q : TorusSite d L → ℝ) :
    (∑ j, ∑ a ∈ Finset.univ \ outsideTerms j R P,
      w a * ∑ l ∈ Finset.univ.filter (P a), q l) =
      ∑ l, switchLoad R P w l * q l := by
  have he (j : TorusSite d L) : Finset.univ \ outsideTerms j R P =
      Finset.univ.filter (fun a => j ∈ switchCenters R (P a)) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_switchCenters]
  simp only [he, Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold switchLoad
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun l a => (if P a l then ((switchCenters R (P a)).card : ℝ) * w a else 0) * q l)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter]
  have hu : Finset.univ.filter (fun j => j ∈ switchCenters R (P a)) = switchCenters R (P a) := by
    ext j
    simp
  rw [hu, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases ha : P a l <;> simp [ha]

end
end IsingStability.Stopped
