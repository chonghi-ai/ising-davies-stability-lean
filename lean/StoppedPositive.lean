import StoppedMarginals
import SurvivalTrace
import SinglePositive

/-!
# Positivity and total traces in the two stopped marginal formulas

Both terms of the decomposition are positive for blockwise positive input.
Every trace identity holds on arbitrary arrays of complex matrices. In
particular the two propagated exit contributions have the same total trace
even though their labels may differ.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Marginals
variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W] (a : Side)

theorem survivorMarginal_pos {y : Good C S → Block W} (hy : ∀ i, psd (y i)) (x : C × S) :
    psd (survivorMarginal a y x) :=
  push_pos (psd_cone W) a.pick (push_pos (psd_cone W) incl hy) x

theorem survivorMarginal_trace (y : Good C S → Block W) :
    ∑ x, matrixTrace W (survivorMarginal a y x) = ∑ i, matrixTrace W (y i) := by
  rw [← total_apply, survivorMarginal, LinearMap.comp_apply, total_push, total_push, total_apply]

variable [DecidableEq S]

theorem outgoingMarginal_pos {z : Bad C S → Block W} (hz : ∀ i, psd (z i)) (x : C × S) :
    psd (outgoingMarginal a z x) :=
  push_pos (psd_cone W) a.pick (push_pos (psd_cone W) Subtype.val hz) x

theorem outgoingMarginal_trace (z : Bad C S → Block W) :
    ∑ x, matrixTrace W (outgoingMarginal a z x) = ∑ e, matrixTrace W (z e) := by
  rw [← total_apply, outgoingMarginal, LinearMap.comp_apply, total_push, total_push, total_apply]

end Marginals

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
    [DecidableEq C] [DecidableEq S] [DecidableEq E]
    (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
    (hk : 0 ≤ κ) (hK : IsGKLS K) (a : Side) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors C S E) (hy : ∀ i, psd (y i))

include hk hK hT hy in
theorem survivorFlow_pos (i : Good (Spin C) (Spin S)) :
    psd (blockFlow (survivorGen g J h β κ K) T y i) :=
  killedFlow_pos (pBall g J h β) (fun j => writeSpin j.val) (commonOp g J h β κ K)
    (pBall_mem g J h β) (common_gkls g J h β κ K hk hK) T hT y hy i

include hk hK hT hy in
theorem survivorTerm_pos (x : Label C S) :
    psd (survivorMarginal a (blockFlow (survivorGen g J h β κ K) T y) x) :=
  survivorMarginal_pos a (survivorFlow_pos g J h β κ K hk hK hT y hy) x

include hk hK in
theorem propagatedExit_pos (_hT : 0 ≤ T) (y : Survivors C S E) (hy : ∀ i, psd (y i))
    (s : ℝ) (hs : s ∈ Set.Icc 0 T) (x : Label C S) :
    psd (propagatedExit g J h β κ K a T y s x) := by
  apply singleFlow_pos g J h β κ K hk hK (T-s) (sub_nonneg.mpr hs.2) _ _ x
  apply outgoingMarginal_pos
  exact exit_pos _ _ _ (psd_cone (Spin E)) (pBall_mem g J h β)
    (survivorFlow_pos g J h β κ K hk hK hs.1 y hy)

include hk hK hT hy in
/-- The time-integrated outgoing term of equation (4.4) is positive blockwise. -/
theorem propagatedExit_integral_pos (x : Label C S) :
    psd (blockIntegral T (propagatedExit g J h β κ K a T y) x) := by
  have hz := marginal_hasIntegral g J h β κ K a hT y
  rw [hz.integral_eq hT]
  exact hz.pos hT (propagatedExit_pos g J h β κ K hk hK a hT y hy) x

include hk hK in
theorem propagatedExit_trace_pointwise (s : ℝ) (hs : s ≤ T) :
    (∑ x, matrixTrace _ (propagatedExit g J h β κ K a T y s x)) =
      ∑ e, matrixTrace _ (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e) := by
  rw [propagatedExit, singleFlow_trace g J h β κ K hk hK _ (sub_nonneg.mpr hs),
    outgoingMarginal_trace]

include hk hK hT in
/-- The two terms of equation (4.4) account for the entire initial trace. -/
theorem propagatedExit_integral_trace :
    (∑ x, matrixTrace _ (blockIntegral T (propagatedExit g J h β κ K a T y) x)) =
      (∑ i, matrixTrace _ (y i)) -
        ∑ i, matrixTrace _ (blockFlow (survivorGen g J h β κ K) T y i) := by
  rw [(marginal_hasIntegral g J h β κ K a hT y).integral_eq hT]
  simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib,
    singleFlow_trace g J h β κ K hk hK T hT, survivorMarginal_trace]

include hk hK hT in
theorem propagatedExit_trace_eq_flux :
    (∑ x, matrixTrace _ (blockIntegral T (propagatedExit g J h β κ K a T y) x)) =
      taggedIntegral T (fun s => ∑ e, matrixTrace _
        (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e)) := by
  rw [propagatedExit_integral_trace g J h β κ K hk hK a hT y]
  exact ((exit_mass_hasIntegral (pBall g J h β) (fun j => writeSpin j.val)
    (commonD g J h β κ K) (common_trace g J h β κ K hk hK) y hT).integral_eq hT).symm

include hk hK hT in
theorem propagatedExit_trace_eq :
    (∑ x, matrixTrace _ (blockIntegral T (propagatedExit g J h β κ K .first T y) x)) =
      ∑ x, matrixTrace _ (blockIntegral T (propagatedExit g J h β κ K .second T y) x) := by
  rw [propagatedExit_integral_trace g J h β κ K hk hK .first hT y,
    propagatedExit_integral_trace g J h β κ K hk hK .second hT y]

include hk hK hT hy in
theorem propagatedExit_integral_bounds :
    let z := ∑ x, matrixTrace _ (blockIntegral T (propagatedExit g J h β κ K a T y) x)
    z.im = 0 ∧ z.re ∈ Set.Icc 0 (∑ i, matrixTrace _ (y i)).re := by
  rw [propagatedExit_trace_eq_flux g J h β κ K hk hK a hT y]
  exact exitIntegral_bounds (pBall g J h β) (fun i => writeSpin i.val) (commonOp g J h β κ K)
    (pBall_mem g J h β) (common_gkls g J h β κ K hk hK) y hy hT

end
end IsingStability.Stopped
