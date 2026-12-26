import ChartOsc

/-!
# Operator norm of a balanced Heisenberg site

The gain is a permutation followed by pinching at the joint spin and
frequency label and multiplication by the diagonal rate matrix. None of
these estimates depends on the number of distinct frequencies.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

theorem norm_sandwich_of_le_one (D O : Block V) (hd : ‖D‖ ≤ 1) :
    ‖D * O * D‖ ≤ ‖O‖ := by
  calc
    _ ≤ ‖D * O‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖D * O‖ := mul_le_of_le_one_right (norm_nonneg _) hd
    _ ≤ ‖D‖ * ‖O‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖O‖ := mul_le_of_le_one_left (norm_nonneg _) hd

section Labels
variable {W : Type} [DecidableEq W] (p : V → W)

/-- Separate the classes with labels in s, retaining one complementary class. -/
def labelPinch (s : Finset W) (O : Block V) : Block V :=
  Matrix.of fun i j =>
    if p i = p j ∨ (p i ∉ s ∧ p j ∉ s) then O i j else 0

def labelSign (u : W) : Block V :=
  Matrix.diagonal fun i => if p i = u then -1 else 1

theorem labelSign_norm (u : W) : ‖labelSign p u‖ ≤ 1 := by
  rw [labelSign, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  by_cases hi : p i = u <;> simp [hi]

theorem labelPinch_insert (u : W) (s : Finset W) (O : Block V) :
    (2 : ℂ) • labelPinch p (insert u s) O =
      labelPinch p s O + labelSign p u * labelPinch p s O * labelSign p u := by
  rw [two_smul]
  ext i j
  simp only [Matrix.add_apply, labelSign, Matrix.mul_diagonal, Matrix.diagonal_mul,
    labelPinch, Matrix.of_apply, Finset.mem_insert]
  by_cases hij : p i = p j
  · rw [hij]
    by_cases hj : p j = u <;> simp [hj]
  by_cases hi : p i = u
  · have hj : p j ≠ u := fun h => hij (hi.trans h.symm)
    simp [hi, hj, Ne.symm hj]
    split <;> simp
  by_cases hj : p j = u
  · simp [hi, hj]
  simp [hij, hi, hj]

theorem labelPinch_norm (s : Finset W) (O : Block V) :
    ‖labelPinch p s O‖ ≤ ‖O‖ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : labelPinch p ∅ O = O := by ext i j; simp [labelPinch]
    rw [he]
  | @insert u s _ ih =>
    have h := (norm_sandwich_of_le_one _ (labelPinch p s O) (labelSign_norm p u)).trans ih
    refine (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp ?_
    calc
      2 * ‖labelPinch p (insert u s) O‖ = ‖(2:ℂ) • labelPinch p (insert u s) O‖ := by
        rw [norm_smul, Complex.norm_two]
      _ ≤ ‖O‖ + ‖O‖ := by
        rw [labelPinch_insert]
        exact (norm_add_le _ _).trans (add_le_add ih h)
      _ = 2 * ‖O‖ := (two_mul _).symm

omit [DecidableEq V] in
theorem labelPinch_image (O : Block V) (i j : V) :
    labelPinch p (Finset.univ.image p) O i j = if p i = p j then O i j else 0 := by
  simp [labelPinch]

end Labels

variable (f : V ≃ V) (spin : V → Bool) (ω : V → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)
    (hr : ∀ w, r w ∈ Set.Icc 0 1) (hk : 0 ≤ κ)

include hr in
theorem diagonal_rate_norm :
    ‖(Matrix.diagonal fun i => (r (ω i) : ℂ))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr (ω i)).1]
  exact (hr _).2

include hf hs in
theorem pauliGain_eq_labelPinch (O : Block V) :
    let p := fun i => (spin i, ω i)
    pauliGain f spin ω r O = (Matrix.diagonal fun i => (r (ω i) : ℂ)) *
      labelPinch p (Finset.univ.image p) (relabelBlock f.symm O) := by
  intro p
  ext i j
  rw [pauliGain_apply f spin ω r hf hs, Matrix.diagonal_mul, labelPinch_image,
    relabelBlock_apply]
  simp only [p, Prod.mk.injEq, Equiv.symm_symm, Complex.real_smul, mul_ite, mul_zero]

include hf hs hr in
theorem pauliGain_norm (O : Block V) : ‖pauliGain f spin ω r O‖ ≤ ‖O‖ := by
  rw [pauliGain_eq_labelPinch f spin ω r hf hs]
  refine (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (diagonal_rate_norm ω r hr)).trans ?_)
  exact (labelPinch_norm _ _ _).trans (relabelBlock_norm _ _).le

include hf hs hr hk in
theorem heisenbergSite_norm (O : Block V) :
    ‖heisenbergSite f spin ω r κ O‖ ≤ (2 + 2 * κ) * ‖O‖ := by
  let C := Matrix.diagonal fun i => (r (ω i) : ℂ)
  have hc : ‖C‖ ≤ 1 := diagonal_rate_norm ω r hr
  have hz : ‖pauliZ spin‖ ≤ 1 := by
    rw [pauliZ, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    cases spin i <;> simp
  have h1 : ‖(1/2:ℝ) • (C * O + O * C)‖ ≤ ‖O‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    have h2 : ‖C * O + O * C‖ ≤ ‖O‖ + ‖O‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc))
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)))
    linarith
  have h3 : ‖κ • (pauliZ spin * O * pauliZ spin - O)‖ ≤ κ * (‖O‖ + ‖O‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_sandwich_of_le_one _ O hz) le_rfl)) hk
  unfold heisenbergSite
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (pauliGain_norm f spin ω r hf hs hr O) h1)) h3).trans ?_)
  exact le_of_eq (by ring)

end
end IsingStability.Stopped
