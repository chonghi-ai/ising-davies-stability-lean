import FixedPerturb
import SiteNorm
import TorusDavies
import Ancilla

/-! # Signed rates and the completely bounded one-site estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


variable {V : Type} [DecidableEq V] [Fintype V]
  (f : V ≃ V) (s : V → Bool) (ω : V → ℝ) (r : ℝ → ℝ)
  (hf : Function.Involutive f) (hs : ∀ i, s (f i) = !s i)
  (b : ℝ) (hb : 0 ≤ b) (hr : ∀ i, |r (ω i)| ≤ b / 2)

omit [DecidableEq V] in
theorem signedSite_sub (q : ℝ → ℝ) (κ : ℝ) :
    siteOp f s ω r κ - siteOp f s ω q κ = siteOp f s ω (fun x => r x - q x) 0 := by
  apply LinearMap.ext
  intro M
  ext i j
  simp only [LinearMap.sub_apply, Matrix.sub_apply,siteOp_apply,mul_zero,ite_self,
    zero_smul,sub_zero,sub_smul]
  split_ifs <;> module

omit [DecidableEq V] in
theorem signedSite_amp (A : Type) [Fintype A] (M : Block (A × V)) :
    amp A (siteOp f s ω r 0) M =
      siteOp ((Equiv.refl A).prodCongr f) (s ∘ Prod.snd) (ω ∘ Prod.snd) r 0 M := rfl

include hf hs hb hr

theorem signedSite_op (O : Block V) :
    ‖heisenbergSite f s ω r 0 O‖ ≤ b * ‖O‖ := by
  let D : Block V := Matrix.diagonal fun i => (r (ω i) : ℂ)
  have hd : ‖D‖ ≤ b / 2 := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ b/2)).mpr fun i => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hr i
  have hg : ‖pauliGain f s ω r O‖ ≤ b / 2 * ‖O‖ := by
    rw [pauliGain_eq_labelPinch f s ω r hf hs]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hd
      ((labelPinch_norm _ _ _).trans (relabelBlock_norm _ _).le) (norm_nonneg _) (by positivity))
  have hl := (Matrix.l2_opNorm_mul D O).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hr' := (Matrix.l2_opNorm_mul O D).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  unfold heisenbergSite
  rw [zero_smul,add_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have ht := (norm_add_le _ _).trans (add_le_add hl hr')
  change ‖pauliGain f s ω r O‖ + (1/2:ℝ)*‖D * O + O * D‖ ≤ _
  linarith only [hg,ht]

theorem signedSite_trace (M : Block V) :
    traceNorm (siteOp f s ω r 0 M) ≤ b * traceNorm M := by
  apply traceNorm_le
  intro O ho
  rw [siteOp_trace_dual f s ω r 0 hf hs]
  exact (traceNorm_test_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((signedSite_op f s ω r hf hs b hb hr O).trans (mul_le_of_le_one_right hb ho))
    (traceNorm_nonneg M))

set_option maxHeartbeats 600000 in
theorem signedSite_complete (A : Type) [Fintype A] [DecidableEq A]
    (M : Block (A × V)) :
    traceNorm (amp A (siteOp f s ω r 0) M) ≤ b * traceNorm M := by
  rw [signedSite_amp]
  refine signedSite_trace ((Equiv.refl A).prodCongr f) (s ∘ Prod.snd) (ω ∘ Prod.snd) r ?_ (fun i => hs i.2) b hb (fun i => hr i.2) M
  rintro ⟨a,i⟩
  exact Prod.ext rfl (hf i)

end
end IsingStability.Stopped
