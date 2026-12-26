import RestrictedFlow

/-!
# Exponentials on finite families of matrix blocks

Marginal and exit maps may change the label type. The exterior matrix indices
stay fixed throughout. Coordinates identify each real-linear map with a
continuous linear map between arrays of entries.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {I J W : Type}

abbrev BVec (I W : Type) := I × W × W → ℂ

def encodeB (x : I → Block W) : BVec I W := fun k => x k.1 k.2.1 k.2.2

def decodeB (v : BVec I W) : I → Block W := fun i => Matrix.of (fun a b => v (i,a,b))

theorem encodeB_decodeB (v : BVec I W) : encodeB (decodeB v) = v := rfl

theorem decodeB_encodeB (x : I → Block W) : decodeB (encodeB x) = x := rfl

/-- Real and imaginary coordinate expansions work for distinct label types. -/
private theorem continuous_array {A B : Type} [Fintype A]
    (T : (A → ℂ) →ₗ[ℝ] (B → ℂ)) : Continuous T := by
  classical
  let e (i : A) (z : ℂ) : A → ℂ := Pi.single i z
  have decompose (x : A → ℂ) :
      x = ∑ i, ((x i).re • e i 1 + (x i).im • e i Complex.I) := by
    funext j
    simp [Finset.sum_apply, e, Pi.single_apply, smul_ite, Complex.real_smul,
      Finset.sum_add_distrib, Complex.re_add_im]
  have formula : ⇑T = fun x => ∑ i, ((x i).re • T (e i 1) + (x i).im • T (e i Complex.I)) := by
    funext x
    conv_lhs => rw [decompose x]
    simp only [map_sum, map_add, map_smul]
  rw [formula]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((Complex.continuous_re.comp (continuous_apply i)).smul continuous_const).add
    ((Complex.continuous_im.comp (continuous_apply i)).smul continuous_const)

def blockLinear (L : (I → Block W) →ₗ[ℝ] (J → Block W)) : BVec I W →ₗ[ℝ] BVec J W where
  toFun v := encodeB (L (decodeB v))
  map_add' v w := by
    change encodeB (L (decodeB v + decodeB w)) = _
    rw [map_add]
    rfl
  map_smul' r v := by
    change encodeB (L (r • decodeB v)) = _
    rw [map_smul]
    rfl

variable [Fintype I] [Fintype W]

def blockCLM (L : (I → Block W) →ₗ[ℝ] (J → Block W)) : BVec I W →L[ℝ] BVec J W :=
  ⟨blockLinear L, continuous_array _⟩

theorem blockCLM_encode (L : (I → Block W) →ₗ[ℝ] (J → Block W)) (x : I → Block W) :
    blockCLM L (encodeB x) = encodeB (L x) := rfl

variable (H : (I → Block W) →ₗ[ℝ] (I → Block W))

def blockFlow (t : ℝ) (x : I → Block W) : I → Block W :=
  decodeB ((NormedSpace.exp (t • blockCLM H)) (encodeB x))

theorem encodeB_blockFlow (t : ℝ) (x : I → Block W) :
    encodeB (blockFlow H t x) = NormedSpace.exp (t • blockCLM H) (encodeB x) := rfl

theorem blockCLM_pow (n : ℕ) (x : I → Block W) :
    (blockCLM H ^ n) (encodeB x) = encodeB ((H ^ n) x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, blockCLM_encode]

/-- Exponential evaluation at one exterior matrix entry of a fixed label. -/
def blockEval (x : I → Block W) (i : I) (a b : W) : (BVec I W →L[ℝ] BVec I W) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I × W × W => ℂ) (i,a,b)).comp
    (ContinuousLinearMap.apply ℝ (BVec I W) (encodeB x))

theorem blockFlow_series (t : ℝ) (x : I → Block W) (i : I) (a b : W) :
    HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • ((H^n) x i a b))
      (blockFlow H t x i a b) := by
  have hs := (blockEval x i a b).hasSum (EntryFlow.exp_terms (blockCLM H) t)
  have hev (n : ℕ) : blockEval x i a b (blockCLM H ^ n) = (H ^ n) x i a b :=
    congrFun (blockCLM_pow H n x) (i,a,b)
  simp only [map_smul, hev] at hs
  exact hs

theorem blockFlow_zero (x : I → Block W) : blockFlow H 0 x = x := by
  unfold blockFlow
  have hz : (0 : ℝ) • blockCLM H = 0 := by
    ext v i
    change (0 : ℝ) • blockCLM H v i = 0
    simp
  rw [hz, NormedSpace.exp_zero]
  rfl

theorem blockFlow_add (s t : ℝ) (x : I → Block W) :
    blockFlow H (s + t) x = blockFlow H s (blockFlow H t x) :=
  congrArg (fun T : BVec I W →L[ℝ] BVec I W => decodeB (T (encodeB x)))
    (EntryFlow.exp_add (blockCLM H) s t)

theorem blockFlow_map_add (t : ℝ) (x y : I → Block W) :
    blockFlow H t (x + y) = blockFlow H t x + blockFlow H t y := by
  change decodeB (NormedSpace.exp (t • blockCLM H) (encodeB x + encodeB y)) = _
  rw [map_add]
  rfl

theorem blockFlow_map_smul (t r : ℝ) (x : I → Block W) :
    blockFlow H t (r • x) = r • blockFlow H t x := by
  change decodeB (NormedSpace.exp (t • blockCLM H) (r • encodeB x)) = _
  rw [map_smul]
  rfl

variable [DecidableEq I]

/-- The family exponential agrees with the compression of the full evolution
when the label-diagonal subspace is invariant under the generator. -/
theorem blockFlow_eq_restrictedFlow (H : Block (I × W) →ₗ[ℝ] Block (I × W))
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (t : ℝ) (ht : 0 ≤ t) (y : I → Block W) :
    blockFlow (restrictedGen H) t y = restrictedFlow (EntryFlow.flow H) t y := by
  funext i
  ext a b
  exact (blockFlow_series (restrictedGen H) t y i a b).unique
    (restrictedFlow_hasSum H _ hc (canonical_fullExp H) t ht y i a b)

theorem blockFlow_restricted (H : Block (I × W) →ₗ[ℝ] Block (I × W))
    (hc : ∀ y, H (packBlocks y) = packBlocks (readBlocks (H (packBlocks y))))
    (t : ℝ) (ht : 0 ≤ t) (y : I → Block W) :
    packBlocks (blockFlow (restrictedGen H) t y) = EntryFlow.flow H t (packBlocks y) := by
  rw [blockFlow_eq_restrictedFlow H hc t ht y]
  exact (restrictedFlow_pack H _ hc (canonical_fullExp H) t ht y).symm

end
end IsingStability.Stopped
