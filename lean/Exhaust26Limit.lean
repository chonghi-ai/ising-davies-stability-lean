import Exhaust26Boxes

/-! # Pass count atoms through exhaustion without presupposing finite counts -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


def PoissonInput (μ : Measure Ω) (M : Ω → Measure (Point d)) : Prop :=
  Measurable M ∧ ∀ (K : Type) [Fintype K] (B : K → Set (Point d)),
    (∀ k, MeasurableSet (B k)) → Pairwise (Function.onFun Disjoint B) →
    (∀ k, intensity d (B k) ≠ ⊤) → ∀ c : K → ℕ,
    μ {ω | ∀ k, M ω (B k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (B k)).toReal (c k))

theorem nat_atom_limit (f : ℕ → ℝ≥0∞) (y : ℝ≥0∞)
    (hf : Tendsto f atTop (𝓝 y)) (hn : ∀ n, ∃ m : ℕ, f n = m)
    (hl : ∀ n, f n ≤ y) (c : ℕ) :
    ∀ᶠ n in atTop, f n = (c : ℝ≥0∞) ↔ y = c := by
  by_cases he : y = c
  · subst y
    cases c with
    | zero => exact Eventually.of_forall fun n => iff_of_true (by simpa using hl n) rfl
    | succ c =>
      filter_upwards [hf.eventually (lt_mem_nhds (show (c : ℝ≥0∞) < ↑(c+1) by exact_mod_cast Nat.lt_succ_self c))] with n h
      obtain ⟨m,hm⟩ := hn n
      have hh := hl n
      change (c : ℝ≥0∞) < f n at h
      rw [hm] at h hh ⊢
      have he : m = c+1 := le_antisymm (by exact_mod_cast hh) (Nat.succ_le_of_lt (by exact_mod_cast h))
      rw [he]
  filter_upwards [hf.eventually (isOpen_ne.mem_nhds he)] with n h
  exact iff_of_false h he

end Schedule
end ClockGrid
end
end IsingStability.Stopped
