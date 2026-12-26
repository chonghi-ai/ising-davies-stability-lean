import BallCounting
import CenterOscillation

/-!
# The live coefficient in Lemma 4.1

Count the whole core once. Translation invariance actually gives an
identity for the *majorant*, with the minimum retained at each depth.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

def boxVol (d r : ℕ) : ℝ := (((2*r+1)^d : ℕ) : ℝ)

theorem boxVol_pos (d r : ℕ) : 0 < boxVol d r := by
  unfold boxVol
  positivity

theorem boxVol_mono (d : ℕ) {r s : ℕ} (h : r ≤ s) : boxVol d r ≤ boxVol d s := by
  unfold boxVol
  exact_mod_cast Nat.pow_le_pow_left (show 2*r+1 ≤ 2*s+1 by omega) d

theorem geoBall_le_box (o : TorusSite d L) (r : ℕ) :
    ((geoBall o r).card : ℝ) ≤ boxVol d r := by
  unfold boxVol
  exact_mod_cast geoBall_card_le o r

def liveCoeff (o : TorusSite d L) (R : ℕ) (T u : ℝ) : ℝ :=
  ∑ k ∈ geoBall o (R-2), coreWeight d R T u (torusDepth o k)

theorem live_sum_eq (o : TorusSite d L) (R : ℕ) (T u : ℝ) (x : TorusSite d L → ℝ) :
    (∑ j, ∑ k ∈ geoBall j (R-2), coreWeight d R T u (torusDepth j k) * x k) =
      liveCoeff o R T u * ∑ k, x k :=
  geoBall_sum_profile o (R-2) (coreWeight d R T u) x

theorem liveCoeff_card (o : TorusSite d L) (R : ℕ) (T u : ℝ) (hd : 0 < d)
    (hT : 0 ≤ T) (hu : 0 ≤ u) :
    liveCoeff o R T u ≤ ((geoBall o (R-2)).card : ℝ) *
      (u + speedTheta d (halfLayer R) T) := by
  unfold liveCoeff
  refine (Finset.sum_le_sum (s := geoBall o (R-2)) fun k _ =>
    coreWeight_uniform d R T u hT hu hd (torusDepth o k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem liveFactor_nonneg (d R : ℕ) (T u : ℝ) (hT : 0 ≤ T) (hu : 0 ≤ u) :
    0 ≤ u + speedTheta d (halfLayer R) T :=
  add_nonneg hu ((speedTerm_nonneg d _ T hT).trans (speedTerm_le_theta d _ T hT))

theorem liveCoeff_box (o : TorusSite d L) (R : ℕ) (T u : ℝ) (hd : 0 < d)
    (hT : 0 ≤ T) (hu : 0 ≤ u) :
    liveCoeff o R T u ≤ boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) :=
  (liveCoeff_card o R T u hd hT hu).trans (mul_le_mul_of_nonneg_right
    (geoBall_le_box o _) (liveFactor_nonneg d R T u hT hu))

/-- The requested change in the coefficient is strict at positive times. -/
theorem one_lt_two_coefficient (d R : ℕ) (T u : ℝ) (hd : 0 < d) (hT : 0 < T) :
    boxVol d R * (u + speedTheta d (halfLayer R) T) <
      boxVol d R * (u + 2 * speedTheta d (halfLayer R) T) := by
  have hp := (speedTerm_nonneg d (halfLayer R) T hT.le).trans_lt
    (speedTerm_lt_theta d _ T hd hT)
  exact mul_lt_mul_of_pos_left (add_lt_add_right (by linarith) _) (boxVol_pos d R)

end
end IsingStability.Stopped
