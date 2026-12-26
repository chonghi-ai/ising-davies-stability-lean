import BlockFlow
import StoppedDerivative
import Lemma44
import TaggedFTC

/-!
# Total mass in the stopped expansion

Trace conservation for the common generator is the only hypothesis on D.
The identity holds for general complex blocks and does not use positivity.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- Sum the diagonal entries of all blocks in the coordinate chart. -/
def blockTraceCLM (I W : Type) [Fintype I] [Fintype W] : BVec I W →L[ℝ] ℂ where
  toFun v := ∑ i : I, ∑ j : W, v (i, j, j)
  map_add' v w := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
  cont := continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun j _ => continuous_apply (i, j, j)))

theorem blockTraceCLM_encode {I W : Type} [Fintype I] [Fintype W] (x : I → Block W) :
    blockTraceCLM I W (encodeB x) = ∑ i, matrixTrace W (x i) := rfl

section Exit
variable {C S I W : Type} [Fintype C] [Fintype S] [DecidableEq S] [Fintype I] [Fintype W]
    (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (D : (S → Block W) →ₗ[ℝ] (S → Block W))
    (hD : ∀ z, ∑ s, matrixTrace W (D z s) = 0)
    (y : Good C S → Block W)

include hD in
/-- The derivative of the surviving trace is the negative outgoing trace. -/
theorem exit_mass_deriv (s : ℝ) :
    HasDerivAt (fun u => ∑ g, matrixTrace W (blockFlow (killedGen p put D) u y g))
      (-(∑ e, matrixTrace W (exitMap p put D (blockFlow (killedGen p put D) s y) e))) s := by
  have hd := (blockTraceCLM (Good C S) W).hasFDerivAt.comp_hasDerivAt s
    (evolveAt_deriv (blockCLM (killedGen p put D)) s (encodeB y))
  exact hd.congr_deriv (eq_neg_of_add_eq_zero_left
    (trace_balance p put D (matrixTrace W) hD (blockFlow (killedGen p put D) s y)))

theorem exit_mass_continuous :
    Continuous (fun s => ∑ e, matrixTrace W (exitMap p put D (blockFlow (killedGen p put D) s y) e)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hd := (blockCLM (exitMap p put D)).hasFDerivAt.comp_hasDerivAt s
    (evolveAt_deriv (blockCLM (killedGen p put D)) s (encodeB y))
  exact ((blockTraceCLM (Bad C S) W).hasFDerivAt.comp_hasDerivAt s hd).continuousAt

include hD in
/-- At every nonnegative horizon the outgoing trace has a Riemann integral
equal to the loss of the surviving trace, including at T = 0. -/
theorem exit_mass_hasIntegral {T : ℝ} (hT : 0 ≤ T) :
    HasTaggedIntegral T
      (fun s => ∑ e, matrixTrace W (exitMap p put D (blockFlow (killedGen p put D) s y) e))
      ((∑ g, matrixTrace W (y g)) -
        ∑ g, matrixTrace W (blockFlow (killedGen p put D) T y g)) := by
  have h := tagged_ftc
    (F := fun s => -(∑ g, matrixTrace W (blockFlow (killedGen p put D) s y g))) hT
    (fun s => (exit_mass_deriv p put D hD y s).neg.congr_deriv (neg_neg _))
    (exit_mass_continuous p put D y)
  simpa only [blockFlow_zero, neg_sub_neg] using h

include hD in
/-- Exact mass balance for the stopped evolution. -/
theorem exit_mass_balance {T : ℝ} (hT : 0 ≤ T) :
    (∑ g, matrixTrace W (blockFlow (killedGen p put D) T y g)) +
    taggedIntegral T
      (fun s => ∑ e, matrixTrace W (exitMap p put D (blockFlow (killedGen p put D) s y) e)) =
    ∑ g, matrixTrace W (y g) := by
  rw [(exit_mass_hasIntegral p put D hD y hT).integral_eq hT, add_sub_cancel]

end Exit

/-- For spin writes the flux is supported on shared sites and is weighted by
the difference of the two thresholds at that site. -/
theorem spin_exit_mass {C S I W : Type} [Fintype C] [Fintype S] [Fintype I] [Fintype W]
    [DecidableEq C] [DecidableEq S] (site : I → Sum C S)
    (p : I → Spin C × Spin S → ℝ) (D : (Spin S → Block W) →ₗ[ℝ] (Spin S → Block W))
    (hD : ∀ z, ∑ s, matrixTrace W (D z s) = 0)
    (y : Good (Spin C) (Spin S) → Block W) {T : ℝ} (hT : 0 ≤ T) :
    let G := killedGen p (fun i => writeSpin (site i)) D
    (∑ g, matrixTrace W (blockFlow G T y g)) +
      taggedIntegral T (fun s => ∑ i, ∑ g : Good (Spin C) (Spin S),
        (if (site i).isRight then |p i (g.1.1,g.2) - p i (g.1.2,g.2)| else 0) •
          matrixTrace W (blockFlow G s y g)) =
      ∑ g, matrixTrace W (y g) := by
  have h (z : Good (Spin C) (Spin S) → Block W) :=
    congrArg (matrixTrace W) (exit_flux site p D z)
  simp only [map_sum, map_smul] at h
  simpa only [h] using exit_mass_balance p (fun i => writeSpin (site i)) D hD y hT

end
end IsingStability.Stopped
