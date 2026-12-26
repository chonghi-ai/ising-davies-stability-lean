import UniformMarkRestore

/-! # A right inverse for continuous-to-binned projection -/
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
    (q : ClockJoint A s) (hq : ∀ n u m U, 0 ≤ q n u m U)
    (hm : ClockMarginals s t q) (hl : ClockSupport s p depth k q)

def restore : Joint A := fun n u U => spread s h1 (fun m => q n u m U)

include hs hq hm in
theorem restore_marginal : Marginal t (restore s h1 q) := by
  intro n u
  exact spread_sum s h1 hs (fun U m => q n u m U) (fun U m => hq n u m U)
    _ ((clockMarginals_iff s q t).mp hm n u)

include hs hq hm in
theorem project_restore : project s h1 (restore s h1 q) = q := by
  funext n u m U
  exact weighted_read s h1 hs (fun V j => q n u j V) (fun V j => hq n u j V)
    _ ((clockMarginals_iff s q t).mp hm n u) U m

omit [Fintype A] in
include hp hq hl in
theorem restore_legal : Legal p depth k (restore s h1 q) := by
  intro n u U
  exact spread_ae s h1 (fun m => q n u m U)
    (fun v h => history_of_support s h1 p hp depth k q hl u v U h)
    (fun m => hq n u m U)

include h1 hs hp hq hm hl in
theorem lift :
    ∃ Q : Joint A, Marginal t Q ∧ Legal p depth k Q ∧ project s h1 Q = q :=
  ⟨restore s h1 q,restore_marginal s h1 hs t q hq hm,restore_legal s h1 p hp depth k q hq hl,
    project_restore s h1 hs t q hq hm⟩

include h1 hs hp in
theorem site_to_window (y : ℝ) (hw : SiteClockWindow s p depth k x t y) :
    Window p depth k x t y := by
  obtain ⟨r,hr,hM,hL,he⟩ := hw
  obtain ⟨Q,hQ,hS,h⟩ := lift s h1 hs p hp depth k t r hr hM hL
  subst r
  exact ⟨Q,hQ,hS,he.congr_fun fun n => (project_terminal s h1 x t Q hQ n).symm⟩

include h1 hs hp ht in
theorem window_iff_site (y : ℝ) :
    Window p depth k x t y ↔ SiteClockWindow s p depth k x t y :=
  ⟨window_to_site s h1 hs p depth k x t ht y,site_to_window s h1 hs p hp depth k x t y⟩

end UniformMark
end
end IsingStability.Stopped
