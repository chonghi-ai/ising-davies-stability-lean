import PairTraceBounds
import StoppedTrace

/-!
# Observable estimates on the two terms of (4.9)

The oscillation estimate retains the remaining time. A second, uniform
estimate follows directly from positivity of each propagated marginal.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

theorem physical_xOsc (i : C ⊕ S) (A : Block (Basis3 C S E)) :
    xOsc i A =
      ‖pauliX (physicalFlip (.inl i)) * A * pauliX (physicalFlip (.inl i)) - A‖ := rfl

def fluxAt (y : Survivors C S E) (s : ℝ) : ℂ :=
  ∑ e, matrixTrace _ (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e)

def remainingOsc (T : ℝ) (A : Block (Basis3 C S E)) (s : ℝ) : ℝ :=
  ∑ i, xOsc i (flowDual (cutGen g J h β κ K) (T-s) A)

variable (hk : 0 ≤ κ) (hK : IsGKLS K) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors C S E) (hy : ∀ i, psd (y i)) (A : Block (Basis3 C S E))

include hk hK hy in
theorem departure_psd {s : ℝ} (hs : 0 ≤ s) :
    ∀ e, psd (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e) :=
  exit_pos _ _ _ (psd_cone (Spin E)) (pBall_mem g J h β)
    (survivorFlow_pos g J h β κ K hk hK hs y hy)

include hk hK hy in
theorem fluxAt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ (fluxAt g J h β κ K y s).re := by
  rw [fluxAt, Complex.re_sum]
  exact Finset.sum_nonneg fun e _ =>
    psd_trace_nonneg (departure_psd g J h β κ K hk hK y hy hs e)

include hk hK hy in
theorem traceOut_osc_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    ‖traceOut g J h β κ K T y A s‖ ≤
      (fluxAt g J h β κ K y s).re * remainingOsc g J h β κ K T A s := by
  have ht := exit_mass_telescope _ (departure_psd g J h β κ K hk hK y hy hs.1)
    (flowDual (cutGen g J h β κ K) (T-s) A)
  rw [marginalGap_eq] at ht
  exact ht

include hk hK in
theorem traceOut_propagated (s : ℝ) (hs : s ≤ T) :
    traceOut g J h β κ K T y A s =
      cqTest A (propagatedExit g J h β κ K .first T y s) -
      cqTest A (propagatedExit g J h β κ K .second T y s) := by
  simp only [cqTest_apply, matrixExit_eq g J h β κ K _ T y s hs, matrixExit, traceOut,
    trace_flow_dual_real _ (cutGen_gkls g J h β κ K hk hK)]

include hk hK hy in
theorem traceOut_global_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    ‖traceOut g J h β κ K T y A s‖ ≤ (fluxAt g J h β κ K y s).re * (2 * ‖A‖) := by
  have ha (a : Side) : ‖cqTest A (propagatedExit g J h β κ K a T y s)‖ ≤
      (fluxAt g J h β κ K y s).re * ‖A‖ := by
    have hp := pack_psd (propagatedExit_pos g J h β κ K hk hK a (hs.1.trans hs.2) y hy s hs)
    have he := psd_trace_mul_bound _ A hp
    rw [pack_trace, propagatedExit_trace_pointwise g J h β κ K hk hK a y s hs.2] at he
    exact he
  rw [traceOut_propagated g J h β κ K hk hK y A s hs.2, two_mul, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (ha .first) (ha .second))

include hk hK hy in
theorem traceOut_min_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    ‖traceOut g J h β κ K T y A s‖ ≤ (fluxAt g J h β κ K y s).re *
      min (remainingOsc g J h β κ K T A s) (2 * ‖A‖) := by
  rw [mul_min_of_nonneg _ _ (fluxAt_nonneg g J h β κ K hk hK y hy hs.1)]
  exact le_min (traceOut_osc_bound g J h β κ K hk hK y hy A s hs)
    (traceOut_global_bound g J h β κ K hk hK y hy A s hs)

end
end IsingStability.Stopped
