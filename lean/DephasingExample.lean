import SiteGKLS
import Lemma22

/-!
# Dephasing with multiple stationary states

The diagonal is fixed and coherences decay by exp (-t).  This realizes
the pointwise-limit branch of the projection argument in Lemma 2.2.
The two-level example retains a nonzero coherence at every finite time.
Its worst-case trace distance is exactly exp (-t), so the multiplicative
bound in Lemma 2.2 is sharp at all nonnegative times.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.DephasingExample
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable (U : Type) [DecidableEq U]

def pinch : EndBlock U :=
  (Matrix.diagonalLinearMap U ℝ ℂ).comp (Matrix.diagLinearMap U ℝ ℂ)

theorem pinch_apply (M : Block U) : pinch U M = Matrix.diagonal (Matrix.diag M) := rfl

theorem pinch_idem (M : Block U) : pinch U (pinch U M) = pinch U M := by
  simp only [pinch_apply, Matrix.diag_diagonal]

def evolve (t : ℝ) : EndBlock U :=
  pinch U + Real.exp (-t) • (LinearMap.id - pinch U)

theorem evolve_apply (t : ℝ) (M : Block U) :
    evolve U t M = pinch U M + Real.exp (-t) • (M - pinch U M) := rfl

theorem evolve_sub (t : ℝ) (M : Block U) :
    evolve U t M - pinch U M = Real.exp (-t) • (M - pinch U M) := by
  rw [evolve_apply, add_sub_cancel_left]

theorem pinch_evolve (t : ℝ) (M : Block U) : pinch U (evolve U t M) = pinch U M := by
  rw [evolve_apply, map_add, map_smul, map_sub, pinch_idem, sub_self, smul_zero, add_zero]

theorem evolve_convex (t : ℝ) (M : Block U) :
    evolve U t M = Real.exp (-t) • M + (1 - Real.exp (-t)) • pinch U M := by
  rw [evolve_apply, smul_sub, sub_smul, one_smul]
  abel

theorem limit (M : Block U) : Tendsto (fun t => evolve U t M) atTop (𝓝 (pinch U M)) := by
  simpa only [evolve_apply, zero_smul, add_zero] using
    ((Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (M - pinch U M)).const_add (pinch U M))

variable [Fintype U]

open scoped ComplexOrder in
theorem pinch_psd {M : Block U} (hm : psd M) : psd (pinch U M) := by
  have hd : (pinch U M).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i =>
      Complex.nonneg_iff.mpr ⟨psd_diag_nonneg hm i, (psd_diag_im hm i).symm⟩
  refine ⟨hd.isHermitian, fun w => ?_⟩
  have hq := (Complex.nonneg_iff.mp (hd.dotProduct_mulVec_nonneg w)).1
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, ← mul_assoc] at hq
  exact hq

theorem pinch_trace (M : Block U) : matrixTrace U (pinch U M) = matrixTrace U M := by
  simp only [matrixTrace_apply, pinch_apply, Matrix.diagonal_apply_eq, Matrix.diag_apply]

theorem semigroup : StateSemigroup (evolve U) where
  zero M := by simp [evolve_apply]
  add t s _ _ M := by
    rw [evolve_apply U t, pinch_evolve, evolve_sub, smul_smul, evolve_apply,
      neg_add, Real.exp_add]
  state t ht M hm := by
    constructor
    · rw [evolve_convex]
      exact psd_add (psd_smul (Real.exp_pos _).le hm.1)
        (psd_smul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
          (pinch_psd U hm.1))
    · rw [evolve_apply, map_add, map_smul, map_sub, pinch_trace, sub_self, smul_zero,
        add_zero, hm.2]

theorem projection : StateProjection (evolve U) (pinch U) :=
  projection_of_limit _ (semigroup U) _ (fun M _ => limit U M)

def basisState (i : U) : Block U := pureBlock (fun j => if j = i then 1 else 0)

theorem basis_state (i : U) : IsState (basisState U i) := by
  refine ⟨pureBlock_psd _, ?_⟩
  simp [basisState, pureBlock_trace, apply_ite star]

omit [Fintype U] in
theorem basis_fixed (i : U) (t : ℝ) : evolve U t (basisState U i) = basisState U i := by
  have he : pinch U (basisState U i) = basisState U i := by
    ext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [basisState, pureBlock_apply, pinch_apply, Matrix.diagonal_apply, hj, hk]
    exact Ne.symm hk
  rw [evolve_apply, he, sub_self, smul_zero, add_zero]

theorem two_fixed_states [Nontrivial U] :
    ∃ ρ σ : Block U, IsState ρ ∧ IsState σ ∧ ρ ≠ σ ∧
      ∀ t : ℝ, evolve U t ρ = ρ ∧ evolve U t σ = σ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne U
  refine ⟨_, _, basis_state U i, basis_state U j, ?_, fun t =>
    ⟨basis_fixed U i t, basis_fixed U j t⟩⟩
  intro h
  have he := congrArg (fun M : Block U => M i i) h
  simp [basisState, pureBlock_apply, hij] at he

def coherent : Block Bool := (1/2 : ℝ) • pureBlock (fun _ => 1)

theorem coherent_state : IsState coherent := by
  refine ⟨psd_smul (by norm_num : (0 : ℝ) ≤ 1/2) (pureBlock_psd _), ?_⟩
  norm_num [coherent, map_smul, pureBlock_trace, Fintype.sum_bool, Complex.real_smul]

theorem coherence (t : ℝ) : evolve Bool t coherent false true = (Real.exp (-t) : ℂ) / 2 := by
  simp [evolve_apply, pinch_apply, coherent, pureBlock_apply,
    Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem not_instantaneous (t : ℝ) : evolve Bool t coherent ≠ pinch Bool coherent := by
  intro h
  have he := congrArg (fun M : Block Bool => M false true) h
  simp [coherence, pinch_apply] at he

theorem successive [Nonempty U] : SuccessiveMixing (evolve U) (pinch U) :=
  mixing_at_successive_times _ _ (semigroup U) (projection U)

theorem trace_decay (t : ℝ) (ρ : Block U) :
    traceNorm (evolve U t ρ - pinch U ρ) = Real.exp (-t) * traceNorm (ρ - pinch U ρ) := by
  rw [evolve_sub, traceNorm_smul, abs_of_pos (Real.exp_pos _)]

/-- For a single qubit the discarded part is half the difference between
a state and its Pauli Z conjugate. -/
theorem qubit_bound (ρ : Block Bool) (hρ : IsState ρ) :
    traceNorm (ρ - pinch Bool ρ) ≤ 1 := by
  let Z := pauliZ (id : Bool → Bool)
  have hz : Z.conjTranspose = Z ∧ Z * Z = 1 := pauliZ_symmetry _
  have hs : IsState (Z * ρ * Z) := by
    constructor
    · have hp := psd_sandwich Z hρ.1
      rwa [hz.1] at hp
    · change (Z * ρ * Z).trace = 1
      rw [Matrix.trace_mul_cycle, hz.2, Matrix.one_mul]
      exact hρ.2
  have he : ρ - pinch Bool ρ = (1/2 : ℝ) • (ρ - Z * ρ * Z) := by
    ext i j
    cases i <;> cases j <;>
      simp [Z, pauliZ, pinch_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Complex.real_smul] <;> ring
  rw [he, traceNorm_smul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [state_distance_le_two ρ _ hρ hs]

/-- Pauli X witnesses equality for the superposition of the two basis states. -/
theorem coherent_attains : traceNorm (coherent - pinch Bool coherent) = 1 := by
  let f : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
  let X := pauliX f
  have hx : X.conjTranspose = X ∧ X * X = 1 := pauliX_symmetry f Bool.not_not
  have hu : ‖X‖ ≤ 1 := by
    have he : ‖X‖ * ‖X‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hx.1, hx.2, norm_one]
    nlinarith
  refine le_antisymm (qubit_bound _ coherent_state) (le_trans ?_ (traceNorm_test _ X hu))
  have he : matrixTrace _ ((coherent - pinch Bool coherent) * X) = 1 := by
    norm_num [matrixTrace_apply, coherent, pinch_apply, pureBlock_apply, X, pauliX, rowFlip,
      Matrix.mul_apply, Fintype.sum_bool, f, Complex.real_smul]
  rw [he, norm_one]

theorem distance (t : ℝ) (ht : 0 ≤ t) :
    mixingDistance (evolve Bool) (pinch Bool) t = Real.exp (-t) := by
  apply le_antisymm
  · apply mixing_le
    intro ρ hρ
    rw [trace_decay]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (qubit_bound ρ hρ)
  · have h := mixing_test _ _ (semigroup Bool) (projection Bool) t ht _ coherent_state
    rwa [trace_decay, coherent_attains, mul_one] at h

theorem successive_equality (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    mixingDistance (evolve Bool) (pinch Bool) (t+s) =
      mixingDistance (evolve Bool) (pinch Bool) t * mixingDistance (evolve Bool) (pinch Bool) s := by
  rw [distance _ (add_nonneg ht hs), distance _ ht, distance _ hs, neg_add, Real.exp_add]

end
end IsingStability.Stopped.DephasingExample
