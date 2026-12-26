import MarkedBranch
import SurvivalTrace
import StoppedDuhamel

/-!
# The common evolution within a deterministic branch

The lift acts fibre by fibre on the pair of core labels. Taking its
exponential thus preserves the trace of each fibre independently.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W]

theorem blockFlow_liftCore (D : (S → Block W) →ₗ[ℝ] (S → Block W)) (t : ℝ) (ht : 0 ≤ t)
    (y : C × S → Block W) (c : C) (s : S) :
    blockFlow (liftCore C D) t y (c,s) = blockFlow D t (fun u => y (c,u)) s := by
  let R : (C × S → Block W) →ₗ[ℝ] (S → Block W) := restrictBlocks (fun u => (c,u))
  let L := blockCLM (liftCore C D)
  have h : ∀ v, blockCLM D (blockCLM R v) = blockCLM R (L v) := by intro v; rfl
  have H := no_flux_intertwines (blockCLM D) L (blockCLM R) h ht (encodeB y)
  exact congrArg (fun v => decodeB v s) H.symm

variable [DecidableEq S] (H : EndBlock (S × W)) (hg : IsGKLS H)
  (t : ℝ) (ht : 0 ≤ t) (y : Good C S → Block W)

include hg ht in
/-- With the set of interior updates empty, only the common generator remains. -/
theorem commonBlock_pos (hy : ∀ i, psd (y i)) (i : Good C S) :
    psd (blockFlow (liftCore (C × C) (restrictedGen H)) t y i) := by
  let p : Empty → C × S → ℝ := Empty.elim
  let put : Empty → C × S → Bool → C × S := Empty.elim
  have h := killedFlow_pos p put H (fun j => j.elim) hg t ht y hy i
  simpa [killedGen_decomposition] using h

include hg ht in
/-- No mark can remove a block during the common part of a step. -/
theorem commonBlock_trace :
    ∑ i, matrixTrace _ (blockFlow (liftCore (C × C) (restrictedGen H)) t y i) =
    ∑ i, matrixTrace _ (y i) := by
  let p : Empty → C × S → ℝ := Empty.elim
  let put : Empty → C × S → Bool → C × S := Empty.elim
  have h := exit_mass_balance p put _ (restrictedGen_trace H hg) y ht
  simpa [killedGen_decomposition, exit_eq, taggedIntegral_zero_fun ht] using h

end
end IsingStability.Stopped
