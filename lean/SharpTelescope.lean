import SharpFlip
import FlipObservable
import FlipTelescope

/-!
# Sharpness of the full coupling inequality (4.10)

A single positive atom has total trace one. Both the difference of its
marginal expectations and the trace-weighted sum of oscillations are two.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator

def sharpPair : Label Unit Empty × Label Unit Empty → Block Unit :=
  atom (sharpPlus, sharpMinus) sharpRho

theorem sharpPair_psd : ∀ z, psd (sharpPair z) :=
  atom_pos (psd_cone Unit) sharp_psd _

theorem sharpPair_trace : (∑ z, matrixTrace Unit (sharpPair z)) = 1 := by
  rw [← total_apply, sharpPair, total_atom, matrixTrace_apply, Fintype.sum_unique]
  simp [sharpRho]

theorem sharp_diffFin : diffFin sharpPlus sharpMinus = {sharpSite} := by
  have h := (flipList_eq_iff [sharpSite] (by simp) sharpPlus sharpMinus).mp sharp_flip
  simpa using h.symm

theorem sharp_xOsc : xOsc sharpSite sharpZ = 2 := sharp_variation

theorem sharpPair_lhs :
    ‖cqTest sharpZ (push Prod.fst sharpPair) - cqTest sharpZ (push Prod.snd sharpPair)‖ = 2 := by
  rw [sharpPair, push_atom, push_atom, cqTest_apply, cqTest_apply, ← map_sub, ← Matrix.sub_mul]
  exact sharp_expectation

theorem sharpPair_rhs :
    (∑ z, (matrixTrace Unit (sharpPair z)).re *
      ∑ i ∈ diffFin z.1 z.2, xOsc i sharpZ) = 2 := by
  rw [Finset.sum_eq_single_of_mem (sharpPlus, sharpMinus) (Finset.mem_univ _)]
  · simp [sharpPair, atom_apply, sharp_mass, sharp_diffFin, sharp_xOsc]
  · intro z _ h
    simp [sharpPair, atom_apply, Ne.symm h]

theorem sharpPair_eq :
    ‖cqTest sharpZ (push Prod.fst sharpPair) - cqTest sharpZ (push Prod.snd sharpPair)‖ =
      ∑ z, (matrixTrace Unit (sharpPair z)).re *
        ∑ i ∈ diffFin z.1 z.2, xOsc i sharpZ :=
  sharpPair_lhs.trans sharpPair_rhs.symm

theorem sharpPair_optimal (c : ℝ)
    (h : ‖cqTest sharpZ (push Prod.fst sharpPair) - cqTest sharpZ (push Prod.snd sharpPair)‖ ≤
      c * ∑ z, (matrixTrace Unit (sharpPair z)).re *
        ∑ i ∈ diffFin z.1 z.2, xOsc i sharpZ) : 1 ≤ c := by
  rw [sharpPair_lhs, sharpPair_rhs] at h
  linarith

/-- Even on one spin with a normalized positive coupling and a norm-one
observable, the coefficient in (4.10) cannot be smaller than one. -/
theorem one_le_telescope_coefficient (c : ℝ)
    (h : ∀ (y : Label Unit Empty × Label Unit Empty → Block Unit)
      (A : Block (Label Unit Empty × Unit)), (∀ z, psd (y z)) →
      (∑ z, matrixTrace Unit (y z)) = 1 → ‖A‖ = 1 →
      ‖cqTest A (push Prod.fst y) - cqTest A (push Prod.snd y)‖ ≤
        c * ∑ z, (matrixTrace Unit (y z)).re * ∑ i ∈ diffFin z.1 z.2, xOsc i A) :
    1 ≤ c :=
  sharpPair_optimal c (h sharpPair sharpZ sharpPair_psd sharpPair_trace sharp_Z_norm)

end
end IsingStability.Stopped
