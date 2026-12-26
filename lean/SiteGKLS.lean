import GKLS

/-!
# Explicit jump decomposition of a balanced Davies site

The two transverse jumps use the spectral projector on the input side of the
spin flip. Frequencies index the sum without multiplicity, even for degenerate
energy losses. Their nonnegative weights are handled by the GKLS cone.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]
    (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)

include hf in
theorem rowFlip_symmetry (a : A → ℂ) (hconj : ∀ i, star (a (f i)) = a i)
    (hsq : ∀ i, a i * a (f i) = 1) :
    (rowFlip f a).conjTranspose = rowFlip f a ∧ rowFlip f a * rowFlip f a = 1 := by
  constructor
  · apply Matrix.ext
    intro i j
    by_cases h : f i = j
    · subst j
      simp [Matrix.conjTranspose_apply, rowFlip, hf i, hconj]
    · have h' : f j ≠ i := fun e => h (hf.eq_iff.mpr e.symm)
      simp [Matrix.conjTranspose_apply, rowFlip, h, h']
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, rowFlip, Matrix.of_apply, ite_mul, zero_mul,
      Fintype.sum_ite_eq, hf i, Matrix.one_apply]
    split <;> simp [hsq]

include hf in
theorem pauliX_symmetry : (pauliX f).conjTranspose = pauliX f ∧ pauliX f * pauliX f = 1 :=
  rowFlip_symmetry f hf _ (fun _ => star_one _) (fun _ => one_mul _)

include hf hs in
theorem pauliY_symmetry : (pauliY f spin).conjTranspose = pauliY f spin ∧
    pauliY f spin * pauliY f spin = 1 := by
  apply rowFlip_symmetry f hf (fun i => if spin i then -Complex.I else Complex.I)
  · intro i
    rw [hs i]
    cases spin i <;> simp [Complex.conj_I]
  · intro i
    rw [hs i]
    cases spin i <;> simp [Complex.I_mul_I]

theorem pauliZ_symmetry :
    (pauliZ spin).conjTranspose = pauliZ spin ∧ pauliZ spin * pauliZ spin = 1 := by
  constructor
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [pauliZ, Matrix.conjTranspose_apply, apply_ite star]
    · simp [pauliZ, Matrix.conjTranspose_apply, h, Ne.symm h]
  · rw [pauliZ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases spin i <;> simp

theorem freqProj_projection (w : ℝ) :
    (freqProj ω w).conjTranspose = freqProj ω w ∧ freqProj ω w * freqProj ω w = freqProj ω w := by
  constructor
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [freqProj, Matrix.conjTranspose_apply, apply_ite star]
    · simp [freqProj, Matrix.conjTranspose_apply, h, Ne.symm h]
  · rw [freqProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem projected_jump (U P M : Block A)
    (hu : U.conjTranspose = U ∧ U * U = 1) (hp : P.conjTranspose = P ∧ P * P = P) :
    dissipator (U * P) M = U * (P * M * P) * U - (1 / 2 : ℝ) • (P * M + M * P) := by
  have h : (U * P).conjTranspose * (U * P) = P := by
    rw [Matrix.conjTranspose_mul, hu.1, hp.1, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hu.2, Matrix.one_mul, hp.2]
  rw [dissipator_apply, h, Matrix.conjTranspose_mul, hu.1, hp.1]
  simp only [Matrix.mul_assoc]

include hf hs in
theorem transverse_jump_pair (w : ℝ) (M : Block A) :
    dissipator (pauliX f * freqProj ω w) M + dissipator (pauliY f spin * freqProj ω w) M =
    transversePair f spin (freqProj ω w * M * freqProj ω w) -
      (freqProj ω w * M + M * freqProj ω w) := by
  rw [projected_jump _ _ _ (pauliX_symmetry f hf) (freqProj_projection ω w),
    projected_jump _ _ _ (pauliY_symmetry f spin hf hs) (freqProj_projection ω w),
    sub_add_sub_comm, ← add_smul, add_halves, one_smul]
  rfl

theorem dissipator_Z (M : Block A) : dissipator (pauliZ spin) M =
    pauliZ spin * M * pauliZ spin - M := by
  obtain ⟨h₁, h₂⟩ := pauliZ_symmetry spin
  rw [dissipator_apply, h₁, h₂, Matrix.one_mul, Matrix.mul_one, smul_add,
    ← add_smul, add_halves, one_smul]

include hf hs in
theorem transverse_gain_entry (M : Block A) (i j : A) :
    (∑ w ∈ Finset.univ.image ω,
      (r w / 2) • transversePair f spin (freqProj ω w * M * freqProj ω w)) i j =
    if spin (f i) = spin (f j) ∧ ω (f i) = ω (f j) then r (ω (f i)) • M (f i) (f j) else 0 := by
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (ω (f i))
    (Finset.mem_image_of_mem ω (Finset.mem_univ (f i)))]
  · rw [Matrix.smul_apply, transversePair_apply f spin hf hs, freqProj, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hs i, hs j]
    by_cases h : spin i = spin j <;> by_cases g : ω (f i) = ω (f j) <;>
      simp [h, g, eq_comm (a := ω (f j)), Complex.real_smul]
    ring
  · intro w _ hw
    simp [Matrix.smul_apply, transversePair_apply f spin hf hs, freqProj, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Ne.symm hw]

theorem frequency_half_sum :
    (∑ w ∈ Finset.univ.image ω, (r w / 2) • freqProj ω w) =
      Matrix.diagonal (fun i => ((r (ω i) / 2 : ℝ) : ℂ)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (ω i)
    (Finset.mem_image_of_mem ω (Finset.mem_univ i))]
  · by_cases hij : i = j
    · subst j
      simp [freqProj, Complex.real_smul]
    · simp [freqProj, hij]
  · intro w _ hw
    by_cases hij : i = j
    · subst j
      simp [freqProj, Ne.symm hw]
    · simp [freqProj, hij]

theorem transverse_loss_entry (M : Block A) (i j : A) :
    (∑ w ∈ Finset.univ.image ω, (r w / 2) • (freqProj ω w * M + M * freqProj ω w)) i j =
    ((r (ω i) + r (ω j)) / 2) • M i j := by
  simp only [smul_add, Finset.sum_add_distrib, ← Matrix.smul_mul _ _ M, ← Matrix.mul_smul M _ _,
    ← Matrix.sum_mul, ← Matrix.mul_sum, frequency_half_sum, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

include hf hs in
/-- The jump at energy loss w is the flip after projecting onto the full w-eigenspace. -/
theorem siteOp_jump_representation :
    siteOp f spin ω r κ =
    (∑ w ∈ Finset.univ.image ω, (r w / 2) •
      (dissipator (pauliX f * freqProj ω w) + dissipator (pauliY f spin * freqProj ω w))) +
    κ • dissipator (pauliZ spin) := by
  apply LinearMap.ext
  intro M
  apply Matrix.ext
  intro i j
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    transverse_jump_pair f spin ω hf hs, smul_sub, Finset.sum_sub_distrib, dissipator_Z]
  rw [Matrix.add_apply, Matrix.sub_apply, transverse_gain_entry f spin ω r hf hs,
    transverse_loss_entry, ← smul_sub, pauliZ_term, siteOp_apply, sub_eq_add_neg]

omit [DecidableEq A] in
include hf hs in
theorem siteOp_gkls (hr : ∀ w, 0 ≤ r w) (hk : 0 ≤ κ) : IsGKLS (siteOp f spin ω r κ) := by
  classical
  rw [siteOp_jump_representation f spin ω r κ hf hs]
  refine .add (IsGKLS.sum _ _ (fun w _ => ?_)) (.scale hk (.jump _))
  exact .scale (div_nonneg (hr w) (by norm_num)) (.add (.jump _) (.jump _))

end
end IsingStability.Stopped
