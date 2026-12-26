import ExitMass
import KilledPositive
import Lemma43
import TaggedMaps

/-!
# Survival and cumulative exit masses in Lemma 4.6

The traces are complex throughout the linear identities. For positive
inputs both masses are real and nonnegative. Neither trace-one input nor
strict positivity of any individual block is required.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- Preserve the closed right half-plane under integration. -/
theorem HasTaggedIntegral.re_nonneg {T : ℝ} {f : ℝ → ℂ} {z : ℂ}
    (h : HasTaggedIntegral T f z) (hT : 0 ≤ T) (hf : ∀ s ∈ Set.Icc 0 T, 0 ≤ (f s).re) :
    0 ≤ z.re := by
  refine h.mem_closed_cone hT (C := {x : ℂ | 0 ≤ x.re})
    (isClosed_le continuous_const Complex.continuous_re) (by simp) ?_ ?_ hf
  · intro x y hx hy
    change 0 ≤ (x + y).re
    rw [Complex.add_re]
    exact add_nonneg hx hy
  · intro r hr x hx
    change 0 ≤ (r • x).re
    rw [Complex.smul_re, smul_eq_mul]
    exact mul_nonneg hr hx

variable {C S I W : Type} [Fintype C] [Fintype S] [DecidableEq S] [Fintype I] [Fintype W]
    (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (H : EndBlock (S × W)) (hp : ∀ i x, p i x ∈ Set.Icc 0 1) (hg : IsGKLS H)
    (y : Good C S → Block W) (hy : ∀ i, psd (y i))

include hg in
theorem restrictedGen_trace (z : S → Block W) :
    ∑ s, matrixTrace W (restrictedGen H z s) = 0 := by
  rw [restrictedGen_apply, read_trace]
  exact hg.trace _

include hp hg hy

/-- The instantaneous outgoing trace is nonnegative at every nonnegative time. -/
theorem exitFlux_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (∑ e, matrixTrace W (exitMap p put (restrictedGen H)
      (blockFlow (killedGen p put (restrictedGen H)) t y) e)).re := by
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun e _ =>
    psd_trace_nonneg (exit_pos p put _ (psd_cone W) hp (killedFlow_pos p put H hp hg t ht y hy) e)

/-- The nonnegative exit flux bounds the surviving mass by its initial value. -/
theorem killedFlow_trace_le {T : ℝ} (hT : 0 ≤ T) :
    (∑ g, matrixTrace W (blockFlow (killedGen p put (restrictedGen H)) T y g)).re ≤
      (∑ g, matrixTrace W (y g)).re := by
  have h := exit_mass_hasIntegral p put _ (restrictedGen_trace H hg) y hT
  have hn := h.re_nonneg hT (fun _ hs => exitFlux_nonneg p put H hp hg y hy hs.1)
  rw [Complex.sub_re] at hn
  exact sub_nonneg.mp hn

/-- Restart at the earlier time to compare arbitrary nonnegative times. -/
theorem killedFlow_trace_antitone :
    AntitoneOn (fun t => (∑ g, matrixTrace W
      (blockFlow (killedGen p put (restrictedGen H)) t y g)).re) (Set.Ici 0) := by
  intro s hs t _ hst
  have h := killedFlow_trace_le p put H hp hg _
    (killedFlow_pos p put H hp hg s hs y hy) (sub_nonneg.mpr hst)
  rw [← blockFlow_add, sub_add_cancel] at h
  exact h

theorem killedFlow_trace_bounds {T : ℝ} (hT : 0 ≤ T) :
    let z := ∑ g, matrixTrace W (blockFlow (killedGen p put (restrictedGen H)) T y g)
    z.im = 0 ∧ z.re ∈ Set.Icc 0 (∑ g, matrixTrace W (y g)).re := by
  have hm := killedFlow_pos p put H hp hg T hT y hy
  refine ⟨?_, ?_, killedFlow_trace_le p put H hp hg y hy hT⟩
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun g _ => psd_trace_im (hm g)
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun g _ => psd_trace_nonneg (hm g)

/-- Over longer intervals the cumulative outgoing mass can only increase. -/
theorem exitIntegral_monotone :
    MonotoneOn (fun T => (taggedIntegral T (fun s => ∑ e, matrixTrace W
      (exitMap p put (restrictedGen H) (blockFlow (killedGen p put (restrictedGen H)) s y) e))).re)
      (Set.Ici 0) := by
  intro s hs t ht hst
  have h := killedFlow_trace_antitone p put H hp hg y hy hs ht hst
  dsimp only
  rw [(exit_mass_hasIntegral p put _ (restrictedGen_trace H hg) y hs).integral_eq hs,
    (exit_mass_hasIntegral p put _ (restrictedGen_trace H hg) y ht).integral_eq ht,
    Complex.sub_re, Complex.sub_re]
  exact sub_le_sub_left h _

theorem exitIntegral_bounds {T : ℝ} (hT : 0 ≤ T) :
    let z := taggedIntegral T (fun s => ∑ e, matrixTrace W (exitMap p put (restrictedGen H)
      (blockFlow (killedGen p put (restrictedGen H)) s y) e))
    z.im = 0 ∧ z.re ∈ Set.Icc 0 (∑ g, matrixTrace W (y g)).re := by
  obtain ⟨hi, hn, hu⟩ := killedFlow_trace_bounds p put H hp hg y hy hT
  have h₀ : (∑ g, matrixTrace W (y g)).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun g _ => psd_trace_im (hy g)
  dsimp only
  rw [(exit_mass_hasIntegral p put _ (restrictedGen_trace H hg) y hT).integral_eq hT,
    Complex.sub_im, h₀, hi, sub_zero, Complex.sub_re]
  exact ⟨rfl, sub_nonneg.mpr hu, sub_le_self _ hn⟩

end
end IsingStability.Stopped
