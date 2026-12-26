import BlockFlow
import PositiveExp
import PositiveStep

/-!
# Positivity for surviving families of exterior blocks

Each label has its own Hermitian positive semidefinite cone. A generator
may move mass between labels. The exponential argument of PositiveExp is
applied to the whole product cone, with the same shift for every label.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

namespace BlockCone

variable {I W : Type} [Fintype W]

/-- The cone at a fixed label is a continuous preimage of the matrix cone. -/
theorem closed_at (i : I) : IsClosed {v : BVec I W | psd (decodeB v i)} := by
  have hc : Continuous (fun v : BVec I W => fun p : W × W => v (i,p)) :=
    continuous_pi fun p => continuous_apply (i,p)
  exact (EntryFlow.psd_closed (A := W)).preimage hc

theorem positive_sum (i : I) (s : Finset ℕ) (g : ℕ → BVec I W)
    (hg : ∀ n, psd (decodeB (g n) i)) : psd (decodeB (∑ n ∈ s, g n) i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact psd_zero
  | @insert n s hn ih => rw [Finset.sum_insert hn]; exact psd_add (hg n) ih

variable [Fintype I]

/-- All powers preserve the product cone simultaneously, before taking
the limit of the series at a fixed label. -/
theorem exp_pos (G : BVec I W →L[ℝ] BVec I W)
    (hg : ∀ v, (∀ j, psd (decodeB v j)) → ∀ j, psd (decodeB (G v) j))
    (t : ℝ) (ht : 0 ≤ t) (v : BVec I W) (hv : ∀ j, psd (decodeB v j)) (i : I) :
    psd (decodeB (NormedSpace.exp (t • G) v) i) := by
  have hp (n : ℕ) : ∀ j, psd (decodeB ((G ^ n) v) j) := by
    induction n with
    | zero => rw [pow_zero]; exact hv
    | succ n ih => rw [pow_succ']; exact hg _ ih
  have hs := (ContinuousLinearMap.apply ℝ (BVec I W) v).hasSum (EntryFlow.exp_terms G t)
  apply (closed_at i).mem_of_tendsto hs
  apply Eventually.of_forall
  intro s
  apply positive_sum
  intro n
  exact psd_smul (div_nonneg (pow_nonneg ht n) (by positivity : (0:ℝ) ≤ n.factorial)) (hp n i)

/-- Remove the positive scalar exponential introduced by the shift. -/
theorem exp_pos_of_shift (G : BVec I W →L[ℝ] BVec I W) (a : ℝ)
    (hg : ∀ v, (∀ j, psd (decodeB v j)) →
      ∀ j, psd (decodeB ((a • (1 : BVec I W →L[ℝ] BVec I W) + G) v) j))
    (t : ℝ) (ht : 0 ≤ t) (v : BVec I W) (hv : ∀ j, psd (decodeB v j)) (i : I) :
    psd (decodeB (NormedSpace.exp (t • G) v) i) := by
  have hu := exp_pos _ hg t ht v hv i
  rw [EntryFlow.exp_shift] at hu
  change psd (Real.exp (t*a) • decodeB (NormedSpace.exp (t • G) v) i) at hu
  have hz := psd_smul (inv_nonneg.mpr (Real.exp_pos (t*a)).le) hu
  rwa [inv_smul_smul₀ (Real.exp_pos _).ne'] at hz

end BlockCone

/-- A fixed perturbation and a scalar shift suffice. No assumption on
trace production or trace preservation is used. -/
theorem blockFlow_pos {I W : Type} [Fintype I] [Fintype W]
    (G : (I → Block W) →ₗ[ℝ] (I → Block W))
    (hs : ∃ (B : (I → Block W) →ₗ[ℝ] (I → Block W)) (c : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ y, (∀ i, psd (y i)) → ∀ i, psd (G y i + ε • B y i + (c / ε) • y i))
    (t : ℝ) (ht : 0 ≤ t) (y : I → Block W) (hy : ∀ i, psd (y i)) (i : I) :
    psd (blockFlow G t y i) := by
  obtain ⟨B,c,h⟩ := hs
  have he (ε : ℝ) (hε : 0 < ε) :
      psd (decodeB (NormedSpace.exp (t • (blockCLM G + ε • blockCLM B)) (encodeB y)) i) := by
    refine BlockCone.exp_pos_of_shift _ (c / ε) ?_ t ht _ hy i
    intro v hv j
    have hp := h ε hε (decodeB v) hv j
    rw [add_comm] at hp
    exact hp
  have hc : Continuous (fun ε : ℝ =>
      NormedSpace.exp (t • (blockCLM G + ε • blockCLM B)) (encodeB y)) :=
    (EntryFlow.exp_perturb (blockCLM G) (blockCLM B) t).clm_apply continuous_const
  have hl := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hp : psd (decodeB (NormedSpace.exp (t • (blockCLM G + (0:ℝ) • blockCLM B)) (encodeB y)) i) :=
    (BlockCone.closed_at i).mem_of_tendsto hl
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using he ε hε)
  have hz : (0:ℝ) • blockCLM B = 0 := by ext v k; change (0:ℝ) • blockCLM B v k = 0; simp
  rw [hz, add_zero] at hp
  exact hp

end
end IsingStability.Stopped
