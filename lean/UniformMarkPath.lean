import UniformMarkBins
import ClockConcatMiddle

/-! # Pathwise coupling on every finite marked word -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable {A : Type} [DecidableEq A] (s : Finset ℝ) (h1 : 1 ∈ s)
    (p : A → Spin A → ℝ) (hp : ∀ i σ, p i σ ∈ s) (depth : A → ℕ) (k : ℕ)

def run : {n : ℕ} → (Fin n → A) → (Fin n → Mark) → Spin A → Spin A
  | 0, _, _, x => x
  | n+1, u, v, x => run (n := n) (fun i => u i.succ) (fun i => v i.succ)
      (heatRing p (some (u 0)) (v 0).val x)

def follow (W : Bool → Spin A) :
    {n : ℕ} → (Fin n → A) → (Fin n → Mark) → (Bool → Spin A) → Prop
  | 0, _, _, U => U = W
  | n+1, u, v, U => ∃ X, follow W (n := n) (Fin.init u) (Fin.init v) X ∧
      ∀ x, depth x < k → ∀ b, U b x =
        heatRing p (some (u (Fin.last n))) (v (Fin.last n)).val (X b) x

variable {n : ℕ}
include hp

theorem ring_eq (i : A) (v : Mark) (x : Spin A) :
    heatRing p (some i) v.val x =
      heatRing p (some i) (Midpoint.mark s (bin s h1 v).val) x := by
  simp only [heatRing,bin_test s h1 v (hp i x)]

theorem run_eq (u : Fin n → A) (v : Fin n → Mark) (x : Spin A) :
    run p u v x = heatRun p s (clockEncode s (u,bins s h1 v)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run,heatRun,ring_eq s h1 p hp,ih]
    rfl

theorem follow_iff (W : Bool → Spin A) (u : Fin n → A) (v : Fin n → Mark)
    (U : Bool → Spin A) :
    follow p depth k W u v U ↔ clockFollow s p depth k W (clockEncode s (u,bins s h1 v)) U := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    rw [follow,clockFollow]
    apply exists_congr
    intro X
    rw [ih]
    simp only [ring_eq s h1 p hp]
    rfl

theorem history_iff (u : Fin n → A) (v : Fin n → Mark) (U : Bool → Spin A) :
    rawHistory p depth k u (fun i => (v i).val) U ↔
      localHistory s p depth k (clockEncode s (u,bins s h1 v)) U :=
  rawHistory_iff_local s p depth k hp u _ _ (fun i => bin_cell s h1 (v i)) U

theorem history_of_support (q : ClockJoint A s) (hq : ClockSupport s p depth k q)
    (u : Fin n → A) (v : Fin n → Mark) (U : Bool → Spin A)
    (hu : 0 < q n u (bins s h1 v) U) :
    rawHistory p depth k u (fun i => (v i).val) U := by
  obtain ⟨w,hw,h⟩ := hq n u (bins s h1 v) U hu
  exact (history_iff s h1 p hp depth k u v U).mpr
    ((rawHistory_iff_local s p depth k hp u w _ hw U).mp h)

end UniformMark
end
end IsingStability.Stopped
