import RestrictedFlow

/-!
# Positivity of the matrix exponential in Lemma 4.3(b)

The argument adapts the scalar shift and limit in IsingGraphBalls_B06.lean,
lines 215–305, to the Hermitian positive semidefinite cone and the shift c/ε.
Both Hermitian symmetry and the real quadratic form inequalities are closed
conditions on the array of entries. The generator acts on all matrices.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

namespace EntryFlow

variable {A : Type} [Fintype A]

theorem psd_closed : IsClosed {v : Coords A | psd (decode v)} := by
  have hs : {v : Coords A | psd (decode v)} =
      (⋂ i : A, ⋂ j : A, {v : Coords A | star (v (j,i)) = v (i,j)}) ∩
      (⋂ x : A → ℂ, {v : Coords A | 0 ≤ (∑ i, ∑ j, star (x i) * v (i,j) * x j).re}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, psd, ← Matrix.ext_iff,
      Matrix.conjTranspose_apply]
    rfl
  rw [hs]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_ <;> fun_prop
  · exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)

theorem psd_sum (s : Finset ℕ) (g : ℕ → Coords A)
    (hg : ∀ n, psd (decode (g n))) : psd (decode (∑ n ∈ s, g n)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact psd_zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact psd_add (hg i) ih

section Exponential
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem exp_shift (G : E) (a t : ℝ) :
    NormedSpace.exp (t • (a • (1:E) + G)) = Real.exp (t*a) • NormedSpace.exp (t • G) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  rw [smul_add, smul_smul, NormedSpace.exp_add_of_commute
    (((Commute.one_left G).smul_left (t*a)).smul_right t)]
  rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem exp_perturb (G B : E) (t : ℝ) :
    Continuous (fun ε : ℝ => NormedSpace.exp (t • (G + ε • B))) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  fun_prop

end Exponential

abbrev Operator (A : Type) [Fintype A] := Coords A →L[ℝ] Coords A

/-- Positivity of every term of the exponential series for a positive map. -/
theorem exp_of_psd (G : Operator A)
    (hg : ∀ v, psd (decode v) → psd (decode (G v))) (t : ℝ) (ht : 0 ≤ t)
    (v : Coords A) (hv : psd (decode v)) :
    psd (decode (NormedSpace.exp (t • G) v)) := by
  have hp (n : ℕ) : psd (decode ((G ^ n) v)) := by
    induction n with
    | zero => rw [pow_zero]; exact hv
    | succ n ih => rw [pow_succ']; exact hg _ ih
  have hs := (ContinuousLinearMap.apply ℝ (Coords A) v).hasSum (exp_terms G t)
  apply psd_closed.mem_of_tendsto hs
  apply Eventually.of_forall
  intro s
  apply psd_sum
  intro n
  exact psd_smul (div_nonneg (pow_nonneg ht n) (by positivity : (0 : ℝ) ≤ n.factorial)) (hp n)

/-- A positive scalar factor can be removed without changing cone membership. -/
theorem exp_of_shift (G : Operator A) (a : ℝ)
    (hg : ∀ v, psd (decode v) → psd (decode ((a • (1 : Operator A) + G) v)))
    (t : ℝ) (ht : 0 ≤ t) (v : Coords A) (hv : psd (decode v)) :
    psd (decode (NormedSpace.exp (t • G) v)) := by
  have hu := exp_of_psd _ hg t ht v hv
  rw [exp_shift] at hu
  change psd (Real.exp (t*a) • decode (NormedSpace.exp (t • G) v)) at hu
  have hz := psd_smul (inv_nonneg.mpr (Real.exp_pos (t*a)).le) hu
  rwa [inv_smul_smul₀ (Real.exp_pos _).ne'] at hz

end EntryFlow
open EntryFlow

/-- The perturbation B is fixed as ε decreases to zero. No sign assumption
on c is needed because the scalar exponential is strictly positive. -/
theorem matrixFlow_pos {A : Type} [Fintype A] (H : Block A →ₗ[ℝ] Block A)
    (hs : ∃ (B : Block A →ₗ[ℝ] Block A) (c : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ M, psd M → psd (H M + ε • B M + (c / ε) • M))
    (t : ℝ) (ht : 0 ≤ t) (M : Block A) (hm : psd M) : psd (EntryFlow.flow H t M) := by
  obtain ⟨B,c,h⟩ := hs
  have he (ε : ℝ) (hε : 0 < ε) :
      psd (decode (NormedSpace.exp (t • (op H + ε • op B)) (encode M))) := by
    refine exp_of_shift _ (c / ε) ?_ t ht _ hm
    intro v hv
    have hp := h ε hε (decode v) hv
    rw [add_comm] at hp
    exact hp
  have hc : Continuous (fun ε : ℝ => NormedSpace.exp (t • (op H + ε • op B)) (encode M)) :=
    (exp_perturb (op H) (op B) t).clm_apply continuous_const
  have hl := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hp : psd (decode (NormedSpace.exp (t • (op H + (0:ℝ) • op B)) (encode M))) :=
    psd_closed.mem_of_tendsto hl (by filter_upwards [self_mem_nhdsWithin] with ε hε using he ε hε)
  have hz : (0:ℝ) • op B = 0 := by ext v i; change (0:ℝ) • op B v i = 0; simp
  rw [hz, add_zero] at hp
  exact hp

end
end IsingStability.Stopped
