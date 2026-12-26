import TorusCutBound
import LiveCoefficient
import CrossColumns

/-!
# Summing all the stopped comparisons

The unconditional theorem keeps a norm cost. For the localized cost,
one common propagator is used at all centres. The sole dynamical input
is pointwise and involves neither a sum over centres nor a pinching.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (F : CutFamily d L) (R : ℕ) (T u : ℝ)
  (O : Block (Spin (TorusSite d L)))

def totalX := ∑ k, fullX k O
def totalQ := ∑ k, fullQ k O
def stoppedSum := ∑ j, cutResponse F R T O j

theorem totalX_nonneg : 0 ≤ totalX O := Finset.sum_nonneg fun i _ => fullX_nonneg i O
theorem totalQ_nonneg : 0 ≤ totalQ O := Finset.sum_nonneg fun i _ => fullQ_nonneg i O

theorem totalX_le_totalQ : totalX O ≤ totalQ O :=
  Finset.sum_le_sum fun i _ => fullX_le_fullQ i O

variable (o : TorusSite d L) (hs : ∀ j, SiteStopBound F j R T u O)

/- An unlocalized exit penalty, available without any propagation input. -/
include hs in
theorem cross_sum_norm :
    stoppedSum F R T O ≤ liveCoeff o R T u * totalX O +
      ((L^d : ℕ) : ℝ) * (speedTerm d (R-1) T * (2 * ‖O‖)) := by
  refine (Finset.sum_le_sum fun j _ => (hs j).globalBound).trans ?_
  rw [Finset.sum_add_distrib, live_sum_eq o, Finset.sum_const, Finset.card_univ,
    torusSite_card, nsmul_eq_mul]
  exact le_rfl

/- Sharp double count of both budgets, before applying any column inequality. -/
include hs in
theorem cross_sum_envelope (B : TorusSite d L → ℝ) (hB : ∀ k, 0 ≤ B k)
    (hp : ∀ j, ∀ t ∈ Set.Icc 0 T, ∀ k ∈ geoBall j R, fullQ k (F j t O) ≤ B k) :
    stoppedSum F R T O ≤ liveCoeff o R T u * totalX O +
      speedTerm d (R-1) T * (((geoBall o R).card : ℝ) * ∑ k, B k) := by
  refine (Finset.sum_le_sum fun j _ => (hs j).localBound B hB (hp j)).trans ?_
  rw [Finset.sum_add_distrib, live_sum_eq o, ← Finset.mul_sum, geoBall_sum_card o]
  exact le_rfl

variable (M : Matrix (TorusSite d L) (TorusSite d L) ℝ)

/-- Restricted to the one input, the times and output sites used in the proof. -/
def CommonPropagation : Prop :=
  ∀ j, ∀ t ∈ Set.Icc 0 T, ∀ k ∈ geoBall j R,
    fullQ k (F j t O) ≤ propEnvelope M t (fun l => fullQ l O) k

structure StoppedSumBounds (m : ℝ) : Prop where
  radial : stoppedSum F R T O ≤ liveCoeff o R T u * totalX O +
    ((geoBall o R).card : ℝ) * Real.exp (m*T) * speedTerm d (R-1) T * totalQ O
  core : stoppedSum F R T O ≤
    boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) * totalX O +
    boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T * totalQ O
  one : stoppedSum F R T O ≤
    boxVol d R * (u + speedTheta d (halfLayer R) T) * totalX O +
    boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T * totalQ O
  original : stoppedSum F R T O ≤
    boxVol d R * (u + 2 * speedTheta d (halfLayer R) T) * totalX O +
    boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T * totalQ O

include hs in
theorem stopped_sum_bounds (hd : 0 < d) (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hM : ∀ i j, 0 ≤ M i j) (m : ℝ) (hm : 0 ≤ m) (hc : ∀ j, ∑ i, M i j ≤ m)
    (hp : CommonPropagation F R T O M) :
    StoppedSumBounds F R T u O o m := by
  let q := fun l => fullQ l O
  have hq : ∀ l, 0 ≤ q l := fun l => fullQ_nonneg l O
  have he := cross_sum_envelope F R T u O o hs (propEnvelope M T q)
    (propEnvelope_nonneg M hM T hT q hq) (fun j t ht k hkj =>
      (hp j t ht k hkj).trans (propEnvelope_mono M hM t T ht.1 ht.2 q hq k))
  have hcol : (∑ k, propEnvelope M T q k) ≤ Real.exp (m*T) * totalQ O :=
    propEnvelope_sum M hM m hm hc T hT q hq
  have hterm := speedTerm_nonneg d (R-1) T hT
  have hrad := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcol (by positivity)) hterm))
  rw [show speedTerm d (R-1) T *
        (((geoBall o R).card : ℝ) * (Real.exp (m*T) * totalQ O)) =
      ((geoBall o R).card : ℝ) * Real.exp (m*T) * speedTerm d (R-1) T * totalQ O by ring] at hrad
  have hc' := hrad.trans (add_le_add
    (mul_le_mul_of_nonneg_right (liveCoeff_box o R T u hd hT hu) (totalX_nonneg O))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (geoBall_le_box o R) (Real.exp_pos _).le)
        (speedTerm_le_theta d (R-1) T hT) hterm
        (mul_nonneg (boxVol_pos d R).le (Real.exp_pos _).le)) (totalQ_nonneg O)))
  have h1 := hc'.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (boxVol_mono d (Nat.sub_le R 2))
      (liveFactor_nonneg d R T u hT hu)) (totalX_nonneg O)) le_rfl)
  refine ⟨hrad, hc', h1, h1.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (boxVol_pos d R).le)
    (totalX_nonneg O)) le_rfl)⟩
  have hn := (speedTerm_nonneg d (halfLayer R) T hT).trans (speedTerm_le_theta d _ T hT)
  linarith

end
end IsingStability.Stopped
