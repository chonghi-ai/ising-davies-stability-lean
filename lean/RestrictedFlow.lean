import BlockChart
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Restriction of the common evolution in Lemma 4.3(b)

The label-diagonal subspace is invariant under the full generator. Restrict
each power there and take sums entrywise. No norm on an operator algebra of
matrices is needed. Positivity and trace preservation refer to all times t ≥ 0.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U W : Type} [DecidableEq U]
  (H : Block (U × W) →ₗ[ℝ] Block (U × W))
  (F : ℝ → Block (U × W) → Block (U × W))

/-- The generator in the coordinates of the diagonal blocks. -/
def restrictedGen : (U → Block W) →ₗ[ℝ] (U → Block W) :=
  readBlocks.comp (H.comp packBlocks)

theorem restrictedGen_apply (y : U → Block W) :
    restrictedGen H y = readBlocks (H (packBlocks y)) := rfl

def restrictedFlow (t : ℝ) (y : U → Block W) : U → Block W :=
  readBlocks (F t (packBlocks y))

/-- Entrywise specification of the full exponential for nonnegative times. -/
def FullExp : Prop := ∀ (t : ℝ), 0 ≤ t → ∀ M i j,
  HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • ((H ^ n) M i j)) (F t M i j)

/-- Invariance of the range suffices. The generator need not preserve its complement. -/
theorem restrictedGen_power
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (y : U → Block W) (n : ℕ) :
    (H ^ n) (packBlocks y) = packBlocks ((restrictedGen H ^ n) y) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    exact hc _

theorem restrictedFlow_hasSum
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (hexp : FullExp H F) (t : ℝ) (ht : 0 ≤ t) (y : U → Block W) (u : U) (i j : W) :
    HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • ((restrictedGen H ^ n) y u i j))
      (restrictedFlow F t y u i j) := by
  have hs := hexp t ht (packBlocks y) (u,i) (u,j)
  simpa only [restrictedGen_power H hc, packBlocks_apply, ite_true, restrictedFlow,
    readBlocks_apply] using hs

/-- The restricted evolution is exactly the exponential series of its own generator. -/
theorem restrictedFlow_eq_tsum
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (hexp : FullExp H F) (t : ℝ) (ht : 0 ≤ t) (y : U → Block W) (u : U) (i j : W) :
    restrictedFlow F t y u i j =
      ∑' n : ℕ, (t^n / n.factorial : ℝ) • ((restrictedGen H ^ n) y u i j) :=
  (restrictedFlow_hasSum H F hc hexp t ht y u i j).tsum_eq.symm

/-- The full evolution of a packed input has no off-diagonal label block. -/
theorem restrictedFlow_pack
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (hexp : FullExp H F) (t : ℝ) (ht : 0 ≤ t) (y : U → Block W) :
    F t (packBlocks y) = packBlocks (restrictedFlow F t y) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  by_cases h : u = v
  · subst v
    simp only [packBlocks_apply, ite_true, restrictedFlow, readBlocks_apply]
  · have hs := hexp t ht (packBlocks y) (u,i) (v,j)
    simp only [restrictedGen_power H hc, packBlocks_apply, ite_eq_right h, smul_zero] at hs
    simp only [packBlocks_apply, ite_eq_right h]
    exact hs.unique hasSum_zero

theorem restrictedFlow_zero (hexp : FullExp H F) (y : U → Block W) :
    restrictedFlow F 0 y = y := by
  funext u
  ext i j
  have hs := hexp 0 le_rfl (packBlocks y) (u,i) (u,j)
  refine hs.unique ?_
  have hterm (n : ℕ) : ((0:ℝ)^n / n.factorial) • ((H ^ n) (packBlocks y) (u,i) (u,j)) =
      if n = 0 then y u i j else 0 := by
    cases n
    · simp [packBlocks_apply]
    · simp
  simp only [hterm]
  exact hasSum_ite_eq 0 _

theorem restrictedFlow_add
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (hexp : FullExp H F)
    (hadd : ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ M, F (s + t) M = F s (F t M))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : U → Block W) :
    restrictedFlow F (s + t) y = restrictedFlow F s (restrictedFlow F t y) := by
  change readBlocks (F (s + t) (packBlocks y)) = _
  rw [hadd s t hs ht, restrictedFlow_pack H F hc hexp t ht y]
  rfl

theorem restrictedFlow_deriv
    (hder : ∀ M i j, HasDerivWithinAt (fun t => F t M i j) (H M i j) (Set.Ici 0) 0)
    (y : U → Block W) (u : U) (i j : W) :
    HasDerivWithinAt (fun t => restrictedFlow F t y u i j)
      (restrictedGen H y u i j) (Set.Ici 0) 0 :=
  hder (packBlocks y) (u,i) (u,j)

variable [Fintype U] [Fintype W]

theorem restrictedFlow_trace
    (htp : ∀ (t : ℝ), 0 ≤ t → ∀ M, matrixTrace (U × W) (F t M) = matrixTrace (U × W) M)
    (t : ℝ) (ht : 0 ≤ t) (y : U → Block W) :
    ∑ u, matrixTrace W (restrictedFlow F t y u) = ∑ u, matrixTrace W (y u) := by
  unfold restrictedFlow
  rw [read_trace, htp t ht, pack_trace]

theorem restrictedFlow_pos
    (hpos : ∀ (t : ℝ), 0 ≤ t → ∀ M, psd M → psd (F t M))
    (t : ℝ) (ht : 0 ≤ t) (y : U → Block W) (hy : ∀ u, psd (y u)) (u : U) :
    psd (restrictedFlow F t y u) :=
  read_psd (hpos t ht _ (pack_psd hy)) u

omit [DecidableEq U] in
/-- The constant term is the only term in the exponential with nonzero trace. -/
theorem fullExp_trace (hexp : FullExp H F)
    (hzero : ∀ M, matrixTrace (U × W) (H M) = 0)
    (t : ℝ) (ht : 0 ≤ t) (M : Block (U × W)) :
    matrixTrace (U × W) (F t M) = matrixTrace (U × W) M := by
  have hs : HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • matrixTrace (U × W) ((H ^ n) M))
      (matrixTrace (U × W) (F t M)) := by
    simp only [matrixTrace_apply, Finset.smul_sum]
    exact hasSum_sum (f := fun i (n : ℕ) => (t^n / n.factorial : ℝ) • ((H ^ n) M i i))
      (fun i _ => hexp t ht M i i)
  refine hs.unique ?_
  have ht' (n : ℕ) : (t^n / n.factorial : ℝ) • matrixTrace (U × W) ((H ^ n) M) =
      if n = 0 then matrixTrace (U × W) M else 0 := by
    cases n
    · simp
    · rw [pow_succ' H, mul_apply_eq_comp, hzero, smul_zero]
      simp
  simp only [ht']
  exact hasSum_ite_eq 0 _

end
end IsingStability.Stopped

/-!
## Existence and uniqueness for the entrywise specification

Use a norm on the finite array of entries and its continuous linear maps.
This construction makes both the semigroup law and the right derivative
consequences of the series, even if no regularity is assumed for F.
-/

namespace IsingStability.Stopped
noncomputable section

namespace EntryFlow
variable {A : Type} [Fintype A]

/-- Continuity by expansion in the real and imaginary coordinate vectors. -/
theorem finite_continuous (T : (A → ℂ) →ₗ[ℝ] (A → ℂ)) : Continuous T := by
  classical
  let e (i : A) (z : ℂ) : A → ℂ := Pi.single i z
  have decompose (x : A → ℂ) :
      x = ∑ i, ((x i).re • e i 1 + (x i).im • e i Complex.I) := by
    funext j
    simp [Finset.sum_apply, e, Pi.single_apply, smul_ite, Complex.real_smul, Finset.sum_add_distrib, Complex.re_add_im]
  have formula : ⇑T = fun x => ∑ i, ((x i).re • T (e i 1) + (x i).im • T (e i Complex.I)) := by
    funext x
    conv_lhs => rw [decompose x]
    simp only [map_sum, map_add, map_smul]
  rw [formula]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((Complex.continuous_re.comp (continuous_apply i)).smul continuous_const).add
    ((Complex.continuous_im.comp (continuous_apply i)).smul continuous_const)

abbrev Coords (A : Type) := A × A → ℂ

def encode (M : Block A) : Coords A := fun k => M k.1 k.2

def decode (v : Coords A) : Block A := Matrix.of fun i j => v (i,j)

variable (H : Block A →ₗ[ℝ] Block A)

def asLinear : Coords A →ₗ[ℝ] Coords A where
  toFun v := encode (H (decode v))
  map_add' v w := by
    change encode (H (decode v + decode w)) = _
    rw [map_add]
    rfl
  map_smul' r v := by
    change encode (H (r • decode v)) = _
    rw [map_smul]
    rfl

def op : Coords A →L[ℝ] Coords A := ⟨asLinear H, finite_continuous _⟩

theorem op_pow (n : ℕ) (M : Block A) :
    (op H ^ n) (encode M) = encode ((H ^ n) M) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rfl

def evaluate (M : Block A) (i j : A) : (Coords A →L[ℝ] Coords A) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A × A => ℂ) (i,j)).comp
    (ContinuousLinearMap.apply ℝ (Coords A) (encode M))

def flow (t : ℝ) (M : Block A) : Block A :=
  decode ((NormedSpace.exp (t • op H)) (encode M))

section Exponential
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem exp_terms (T : E) (t : ℝ) :
    HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • (T ^ n)) (NormedSpace.exp (t • T)) := by
  simpa only [smul_pow, smul_smul, inv_mul_eq_div] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T))

theorem exp_add (T : E) (s t : ℝ) :
    NormedSpace.exp ((s+t) • T) = NormedSpace.exp (s • T) * NormedSpace.exp (t • T) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl T).smul_left s).smul_right t)
    ((NormedSpace.expSeries_radius_eq_top ℝ E).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ E).symm ▸ edist_lt_top _ _)

theorem exp_deriv (T : E) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • T)) T 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const T (0 : ℝ)

end Exponential

theorem hasSum (t : ℝ) (M : Block A) (i j : A) :
    HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • ((H ^ n) M i j)) (flow H t M i j) := by
  have hs := (evaluate M i j).hasSum
    (exp_terms (op H) t)
  have hev (n : ℕ) : evaluate M i j (op H ^ n) = (H ^ n) M i j :=
    congrFun (op_pow H n M) (i,j)
  simp only [map_smul, hev] at hs
  exact hs

theorem add (s t : ℝ) (M : Block A) : flow H (s+t) M = flow H s (flow H t M) := by
  unfold flow
  exact congrArg (fun T : Coords A →L[ℝ] Coords A => decode (T (encode M))) (exp_add (op H) s t)

theorem deriv (M : Block A) (i j : A) :
    HasDerivAt (fun t => flow H t M i j) (H M i j) 0 := by
  have h := (evaluate M i j).hasFDerivAt.comp_hasDerivAt 0
    (exp_deriv (op H))
  exact h

end EntryFlow

variable {U W : Type} [Fintype U] [Fintype W]
  (H : Block (U × W) →ₗ[ℝ] Block (U × W))
  (F : ℝ → Block (U × W) → Block (U × W))

/-- A concrete solution of the entrywise exponential specification exists
for every real-linear generator on these finite matrices. -/
theorem canonical_fullExp : FullExp H (EntryFlow.flow H) :=
  fun t _ M i j => EntryFlow.hasSum H t M i j

theorem fullExp_eq_canonical (hexp : FullExp H F) (t : ℝ) (ht : 0 ≤ t)
    (M : Block (U × W)) : F t M = EntryFlow.flow H t M := by
  ext i j
  exact (hexp t ht M i j).unique (EntryFlow.hasSum H t M i j)

theorem fullExp_add (hexp : FullExp H F)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (M : Block (U × W)) :
    F (s+t) M = F s (F t M) := by
  rw [fullExp_eq_canonical H F hexp (s + t) (add_nonneg hs ht),
    fullExp_eq_canonical H F hexp s hs, fullExp_eq_canonical H F hexp t ht, EntryFlow.add]

theorem fullExp_deriv (hexp : FullExp H F) (M : Block (U × W)) (i j : U × W) :
    HasDerivWithinAt (fun t => F t M i j) (H M i j) (Set.Ici 0) 0 := by
  apply (EntryFlow.deriv H M i j).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
  intro t ht
  rw [fullExp_eq_canonical H F hexp t ht]

variable [DecidableEq U]

theorem restrictedFlow_add_of_exp
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (hexp : FullExp H F) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : U → Block W) :
    restrictedFlow F (s + t) y = restrictedFlow F s (restrictedFlow F t y) :=
  restrictedFlow_add H F hc hexp (fullExp_add H F hexp) s t hs ht y

theorem restrictedFlow_deriv_of_exp (hexp : FullExp H F)
    (y : U → Block W) (u : U) (i j : W) :
    HasDerivWithinAt (fun t => restrictedFlow F t y u i j)
      (restrictedGen H y u i j) (Set.Ici 0) 0 :=
  restrictedFlow_deriv H F (fullExp_deriv H F hexp) y u i j

end
end IsingStability.Stopped
