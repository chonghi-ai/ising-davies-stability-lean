import PositiveStep
import PositiveExp
import ExteriorGKLS

/-!
# Complete positivity of the finite GKLS evolution

Let A be any finite ancillary basis. The action on A × W must retain all
coherences between different ancillary labels. We extend the matrix identities
of ExteriorGKLS to an arbitrary A and identify the amplified flow by comparing
each power of the generator. Neither A nor W needs to be a spin basis.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A W : Type}

/-- The block between two ancillary labels, possibly distinct. -/
def ampBlock (a b : A) : Block (A × W) →ₗ[ℝ] Block W where
  toFun M := Matrix.of fun i j => M (a,i) (b,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ampBlock_apply (a b : A) (M : Block (A × W)) (i j : W) :
    ampBlock a b M i j = M (a,i) (b,j) := rfl

/-- Apply F to every two-sided block. -/
def amp (A : Type) (F : Block W → Block W) (M : Block (A × W)) : Block (A × W) :=
  Matrix.of fun i j => F (ampBlock i.1 j.1 M) i.2 j.2

theorem amp_apply (F : Block W → Block W) (M : Block (A × W)) (i j : A × W) :
    amp A F M i j = F (ampBlock i.1 j.1 M) i.2 j.2 := rfl

def ampGen (A : Type) (K : Block W →ₗ[ℝ] Block W) :
    Block (A × W) →ₗ[ℝ] Block (A × W) where
  toFun := amp A K
  map_add' M N := by
    ext i j
    simp only [amp_apply, map_add, Matrix.add_apply]
  map_smul' r M := by
    ext i j
    simp only [amp_apply, map_smul, Matrix.smul_apply, RingHom.id_apply]

/-- The spin-adapted lift is the same linear map when A is a spin register. -/
theorem ampGen_spin (S : Type) (K : Block W →ₗ[ℝ] Block W) :
    ampGen (Spin S) K = onExterior (S := S) K := rfl

private theorem ampGen_eq (K : Block W →ₗ[ℝ] Block W)
    (L : Block (A × W) →ₗ[ℝ] Block (A × W))
    (h : ∀ a b M, ampBlock a b (L M) = K (ampBlock a b M)) :
    ampGen A K = L := by
  ext M i j
  exact congrArg (fun N : Block W => N i.2 j.2) (h i.1 j.1 M).symm

section Tensor
variable [DecidableEq A]

private def tensorId (A : Type) [DecidableEq A] (V : Block W) : Block (A × W) :=
  packBlocks (fun _ => V)

private theorem tensorId_apply (V : Block W) (i j : A × W) :
    tensorId A V i j = if i.1 = j.1 then V i.2 j.2 else 0 := rfl

private theorem tensorId_adjoint (A : Type) [DecidableEq A] (V : Block W) :
    (tensorId A V).conjTranspose = tensorId A V.conjTranspose := by
  ext i j
  rw [Matrix.conjTranspose_apply, tensorId_apply, tensorId_apply, Matrix.conjTranspose_apply]
  simp [eq_comm (a := j.1), apply_ite star]

private theorem tensorId_neg (A : Type) [DecidableEq A] (V : Block W) :
    tensorId A (-V) = -tensorId A V :=
  map_neg packBlocks (fun _ => V)

variable [Fintype A] [Fintype W]

private theorem ampBlock_mul_left (a b : A) (V : Block W) (M : Block (A × W)) :
    ampBlock a b (tensorId A V * M) = V * ampBlock a b M := by
  ext i j
  simp [ampBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, tensorId_apply, ite_mul]

private theorem ampBlock_mul_right (a b : A) (V : Block W) (M : Block (A × W)) :
    ampBlock a b (M * tensorId A V) = ampBlock a b M * V := by
  ext i j
  simp [ampBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, tensorId_apply, mul_ite]

private theorem tensorId_mul (A : Type) [Fintype A] [DecidableEq A] (V U : Block W) :
    tensorId A V * tensorId A U = tensorId A (V * U) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change ampBlock a b (tensorId A V * tensorId A U) i j = _
  rw [ampBlock_mul_left]
  by_cases h : a = b <;> simp [Matrix.mul_apply, tensorId_apply, ampBlock_apply, h]

private theorem ampGen_jump (A : Type) [Fintype A] [DecidableEq A] (V : Block W) :
    ampGen A (dissipator V) = dissipator (tensorId A V) := by
  apply ampGen_eq
  intro a b M
  rw [dissipator_apply, tensorId_adjoint, tensorId_mul, map_sub, map_smul, map_add,
    ampBlock_mul_right, ampBlock_mul_left, ampBlock_mul_left, ampBlock_mul_right,
    dissipator_apply]

private theorem ampGen_ham (A : Type) [Fintype A] [DecidableEq A] (B : Block W) :
    ampGen A (drift B) = drift (tensorId A B) := by
  apply ampGen_eq
  intro a b M
  rw [drift_apply, map_sub, ampBlock_mul_left, ampBlock_mul_right, drift_apply]

end Tensor

variable [Fintype W] {K : Block W →ₗ[ℝ] Block W}

/-- The amplification of a GKLS generator is again a GKLS generator. -/
theorem IsGKLS.ampGen (hK : IsGKLS K) (A : Type) [Fintype A] :
    IsGKLS (ampGen A K) := by
  classical
  induction hK with
  | zero => exact .zero
  | jump V => rw [ampGen_jump]; exact .jump _
  | ham B hB =>
    rw [ampGen_ham]
    exact .ham _ (by rw [tensorId_adjoint, hB, tensorId_neg])
  | add _ _ ihG ihH => exact .add ihG ihH
  | scale hr _ ih => exact .scale hr ih

omit [Fintype W] in
theorem ampGen_power (K : Block W →ₗ[ℝ] Block W) (a b : A) (M : Block (A × W)) (n : ℕ) :
    ampBlock a b ((ampGen A K ^ n) M) = (K ^ n) (ampBlock a b M) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    rfl

/-- Amplification commutes with exponentiation, including on off-diagonal blocks. -/
theorem amp_flow (A : Type) [Fintype A] (K : Block W →ₗ[ℝ] Block W)
    (t : ℝ) (M : Block (A × W)) :
    amp A (EntryFlow.flow K t) M = EntryFlow.flow (ampGen A K) t M := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have h := EntryFlow.hasSum K t (ampBlock a b M) i j
  simp only [← ampGen_power, ampBlock_apply] at h
  exact h.unique (EntryFlow.hasSum (ampGen A K) t M (a,i) (b,j))

theorem IsGKLS.flow_amp_pos (hK : IsGKLS K) (A : Type) [Fintype A]
    (t : ℝ) (ht : 0 ≤ t) (M : Block (A × W)) (hm : psd M) :
    psd (amp A (EntryFlow.flow K t) M) := by
  classical
  rw [amp_flow]
  exact matrixFlow_pos _ (hK.ampGen A).positiveStep t ht M hm

theorem IsGKLS.flow_amp_trace (hK : IsGKLS K) (A : Type) [Fintype A]
    (t : ℝ) (ht : 0 ≤ t) (M : Block (A × W)) :
    matrixTrace _ (amp A (EntryFlow.flow K t) M) = matrixTrace _ M := by
  rw [amp_flow]
  exact fullExp_trace _ _ (canonical_fullExp _) (hK.ampGen A).trace t ht M

/-- The generator was encoded over the reals, but every GKLS term also
commutes with complex scalar multiplication. -/
theorem IsGKLS.map_complex (hK : IsGKLS K) (z : ℂ) (M : Block W) :
    K (z • M) = z • K M := by
  induction hK with
  | zero => simp
  | jump V =>
    simp only [dissipator_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      smul_comm z (1/2 : ℝ)]
  | ham B _ => simp only [drift_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  | add _ _ ihG ihH => rw [LinearMap.add_apply, LinearMap.add_apply, ihG, ihH, smul_add]
  | @scale r _ _ _ ih =>
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ih, smul_comm r z]

theorem IsGKLS.flow_map_complex (hK : IsGKLS K) (t : ℝ) (z : ℂ) (M : Block W) :
    EntryFlow.flow K t (z • M) = z • EntryFlow.flow K t M := by
  have hpow (n : ℕ) : (K ^ n) (z • M) = z • ((K ^ n) M) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hK.map_complex]
  ext i j
  have hs := EntryFlow.hasSum K t (z • M) i j
  simp only [hpow, Matrix.smul_apply, smul_comm _ z] at hs
  exact hs.unique ((EntryFlow.hasSum K t M i j).mul_left z)

theorem EntryFlow.flow_map_add (K : Block W →ₗ[ℝ] Block W) (t : ℝ) (M N : Block W) :
    EntryFlow.flow K t (M + N) = EntryFlow.flow K t M + EntryFlow.flow K t N := by
  ext i j
  have hs := EntryFlow.hasSum K t (M + N) i j
  simp only [map_add, Matrix.add_apply, smul_add] at hs
  exact hs.unique ((EntryFlow.hasSum K t M i j).add (EntryFlow.hasSum K t N i j))

def IsGKLS.channel (hK : IsGKLS K) (t : ℝ) : Block W →ₗ[ℂ] Block W where
  toFun := EntryFlow.flow K t
  map_add' := EntryFlow.flow_map_add K t
  map_smul' := hK.flow_map_complex t

/-- The finite GKLS evolution gives a complex-linear channel. Every finite
amplification preserves the positive cone and the unnormalised trace. -/
theorem IsGKLS.channel_cptp (hK : IsGKLS K) (t : ℝ) (ht : 0 ≤ t)
    (A : Type) [Fintype A] (M : Block (A × W)) :
    (psd M → psd (amp A (hK.channel t) M)) ∧
    matrixTrace _ (amp A (hK.channel t) M) = matrixTrace _ M :=
  ⟨hK.flow_amp_pos A t ht M, hK.flow_amp_trace A t ht M⟩

end
end IsingStability.Stopped
