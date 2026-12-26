import SiteAction

/-!
# The balanced Davies formula and its trace dual

The input energy loss ω may take the same value on many labels. Each
distinct value contributes just one spectral projector. The rate function
r can in particular be the heat-bath rate. No positivity assumption on
r or κ is needed for this algebraic identity.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]
    (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)

/-- A flip whose row indexed by i has a single nonzero position at f i. -/
def rowFlip (a : A → ℂ) : Block A :=
  Matrix.of fun i j => if f i = j then a i else 0

def pauliX : Block A := rowFlip f (fun _ => 1)

/-- The upper-right entry of the conventional Pauli Y is −i. True is spin +1. -/
def pauliY : Block A := rowFlip f (fun i => if spin i then -Complex.I else Complex.I)

def pauliZ : Block A := Matrix.diagonal (fun i => if spin i then 1 else -1)

def freqProj (w : ℝ) : Block A := Matrix.diagonal (fun i => if ω i = w then 1 else 0)

/-- The two transverse Pauli terms before the frequency projections. -/
def transversePair (O : Block A) : Block A :=
  pauliX f * O * pauliX f + pauliY f spin * O * pauliY f spin

def pauliGain (O : Block A) : Block A :=
  ∑ w ∈ Finset.univ.image ω,
    (r w / 2) • (freqProj ω w * transversePair f spin O * freqProj ω w)

/-- Equation (2.2) on observables, with the anticommutator and optional dephasing. -/
def heisenbergSite (O : Block A) : Block A :=
  let C : Block A := Matrix.diagonal (fun i => (r (ω i) : ℂ))
  pauliGain f spin ω r O - (1 / 2 : ℝ) • (C * O + O * C) +
    κ • (pauliZ spin * O * pauliZ spin - O)

variable (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)

include hf in
theorem rowFlip_sandwich (a : A → ℂ) (O : Block A) (i j : A) :
    (rowFlip f a * O * rowFlip f a) i j = a i * O (f i) (f j) * a (f j) := by
  have hright (k : A) : f k = j ↔ k = f j := hf.eq_iff
  simp only [Matrix.mul_apply, rowFlip, Matrix.of_apply, hright, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

include hf hs in
theorem transversePair_apply (O : Block A) (i j : A) :
    transversePair f spin O i j = if spin i = spin j then 2 * O (f i) (f j) else 0 := by
  have hphase : (if spin i then -Complex.I else Complex.I) *
      (if spin (f j) then -Complex.I else Complex.I) =
      (if spin i = spin j then 1 else -1 : ℂ) := by
    rw [hs j]
    cases spin i <;> cases spin j <;> simp [Complex.I_mul_I]
  rw [transversePair, Matrix.add_apply, pauliX, pauliY,
    rowFlip_sandwich f hf, rowFlip_sandwich f hf, one_mul, mul_one,
    mul_right_comm _ (O (f i) (f j)) _, hphase]
  split <;> ring

include hf hs in
theorem pauliGain_apply (O : Block A) (i j : A) :
    pauliGain f spin ω r O i j =
      if spin i = spin j ∧ ω i = ω j then r (ω i) • O (f i) (f j) else 0 := by
  rw [pauliGain, Matrix.sum_apply, Finset.sum_eq_single_of_mem (ω i)
    (Finset.mem_image_of_mem ω (Finset.mem_univ i))]
  · rw [Matrix.smul_apply, freqProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
      transversePair_apply f spin hf hs]
    by_cases h : spin i = spin j <;> by_cases g : ω i = ω j <;>
      simp [h, g, eq_comm (a := ω j), Complex.real_smul]
    ring
  · intro w _ hw
    simp [Matrix.smul_apply, freqProj, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hw]

theorem pauliZ_term (O : Block A) (i j : A) :
    (κ • (pauliZ spin * O * pauliZ spin - O)) i j =
      -((if spin i = spin j then 0 else 2 * κ : ℝ) • O i j) := by
  rw [Matrix.smul_apply, Matrix.sub_apply, pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases spin i <;> cases spin j <;> simp [Complex.real_smul] <;> ring

include hf hs in
theorem heisenbergSite_apply (O : Block A) (i j : A) :
    heisenbergSite f spin ω r κ O i j =
      (if spin i = spin j ∧ ω i = ω j then r (ω i) • O (f i) (f j) else 0) -
      ((r (ω i) + r (ω j)) / 2) • O i j -
      (if spin i = spin j then 0 else 2 * κ : ℝ) • O i j := by
  unfold heisenbergSite
  rw [Matrix.add_apply, Matrix.sub_apply, pauliZ_term, pauliGain_apply f spin ω r hf hs,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

omit [DecidableEq A] in
include hf in
theorem siteGain_trace_dual (M O : Block A) :
    (∑ i, ∑ j, (if spin (f i) = spin (f j) ∧ ω (f i) = ω (f j)
      then r (ω (f i)) • M (f i) (f j) else 0) * O j i) =
    ∑ i, ∑ j, M i j * (if spin j = spin i ∧ ω j = ω i
      then r (ω j) • O (f j) (f i) else 0) := by
  refine Fintype.sum_equiv f _ _ (fun i => ?_)
  refine Fintype.sum_equiv f _ _ (fun j => ?_)
  simp only [hf j, hf i, eq_comm (a := spin (f j)), eq_comm (a := ω (f j))]
  split
  · next he => rw [he.2, smul_mul_assoc, mul_smul_comm]
  · simp only [mul_zero, zero_mul]

include hf hs in
/-- Ordinary trace pairing on arbitrary complex matrices, without a Hermiticity restriction. -/
theorem siteOp_trace_dual (M O : Block A) :
    matrixTrace A (siteOp f spin ω r κ M * O) = matrixTrace A (M * heisenbergSite f spin ω r κ O) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, siteOp_apply, heisenbergSite_apply f spin ω r κ hf hs,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [siteGain_trace_dual f spin ω r hf]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [add_comm (r (ω i)), smul_mul_assoc, mul_smul_comm]
  · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [eq_comm (a := spin i), smul_mul_assoc, mul_smul_comm]

end
end IsingStability.Stopped
