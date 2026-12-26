import UniformMarkJoint

/-! # Projecting an arbitrary continuous-mark transcript -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable {A : Type} [Fintype A] [DecidableEq A]
variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

variable (p : A → Spin A → ℝ) (hp : ∀ i σ, p i σ ∈ s)
    (depth : A → ℕ) (k : ℕ) (x : A) (t : ℝ) (ht : 0 ≤ t)
    (Q : Joint A) (hm : Marginal t Q) (hl : Legal p depth k Q)

omit [Fintype A] [DecidableEq A] in
theorem project_nonneg : ∀ n u m U, 0 ≤ project s h1 Q n u m U :=
  fun _ _ _ _ => ENNReal.toReal_nonneg

include hm ht hs in
theorem project_marginal : ClockMarginals s t (project s h1 Q) := by
  apply (clockMarginals_iff _ _ _).mpr
  intro n u m
  unfold project
  rw [total_real t Q hm n u _ ht,fibre,law_bins s h1 hs,ENNReal.toReal_ofReal (product_nonneg s hs m)]

omit [Fintype A] in
include hl in
theorem project_support : ClockSupport s p depth k (project s h1 Q) := by
  intro n u m U h
  obtain ⟨v,hv,hU⟩ := positive_witness s h1 _ (hl n u U) m h
  subst m
  exact ⟨_,fun i => bin_cell s h1 (v i),hU⟩

include hm in
theorem project_terminal (n : ℕ) :
    (∑ u, ∑ m, terminalMoment x (project s h1 Q n u m)) = terminal x Q n := by
  apply Fintype.sum_congr
  intro u
  unfold terminalMoment project
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro U
  rw [← Finset.sum_mul,← split_real s h1 _ (finite t Q hm n u U Set.univ)]

include hs h1 ht in
theorem window_to_site (y : ℝ) (hw : Window p depth k x t y) :
    SiteClockWindow s p depth k x t y := by
  obtain ⟨q,hq,hL,he⟩ := hw
  exact ⟨project s h1 q,project_nonneg s h1 q,project_marginal s h1 hs t ht q hq,
    project_support s h1 p depth k q hL,he.congr_fun fun n => project_terminal s h1 x t q hq n⟩

end UniformMark
end
end IsingStability.Stopped
