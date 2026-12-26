import ProjectClockCube

/-!
# Limits of event probabilities on a discrete space

The finite subsums give one inequality for the event and another for its
complement. Exact mass one in the limit prevents escape to infinity.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A : Type} {f : ℕ → A → ℝ} {g : A → ℝ} {u : ℕ → ℝ} {v z : ℝ}

theorem limit_discrete_le (hf : ∀ᶠ i in atTop, (∀ a, 0 ≤ f i a) ∧ HasSum (f i) (u i))
    (hl : ∀ a, Tendsto (fun i => f i a) atTop (𝓝 (g a)))
    (hu : Tendsto u atTop (𝓝 v)) (hg : HasSum g z) : z ≤ v := by
  apply le_of_tendsto hg
  exact Eventually.of_forall (fun s : Finset A =>
    le_of_tendsto_of_tendsto (tendsto_finsetSum s (fun a _ => hl a)) hu
      (hf.mono (fun _ h => sum_le_hasSum s (fun a _ => h.1 a) h.2)))

theorem limit_discrete_test (w : A → ℝ) (hw : ∀ a, w a ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ᶠ i in atTop, (∀ a, 0 ≤ f i a) ∧ HasSum (f i) 1 ∧
      HasSum (fun a => f i a * w a) (u i))
    (hl : ∀ a, Tendsto (fun i => f i a) atTop (𝓝 (g a)))
    (hu : Tendsto u atTop (𝓝 v)) (hg : HasSum g 1) :
    HasSum (fun a => g a * w a) v := by
  have hn (a : A) : 0 ≤ g a := ge_of_tendsto (hl a) (hf.mono (fun _ h => h.1 a))
  have hs : Summable (fun a => g a * w a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hn a) (hw a).1)
      (fun a => mul_le_of_le_one_right (hn a) (hw a).2) hg.summable
  have hm (a : A) := (hl a).mul_const (w a)
  have h1 := limit_discrete_le (hf.mono fun _ h =>
    ⟨fun a => mul_nonneg (h.1 a) (hw a).1, h.2.2⟩) hm hu hs.hasSum
  have h2 := limit_discrete_le (hf.mono fun _ h =>
    ⟨fun a => sub_nonneg.mpr (mul_le_of_le_one_right (h.1 a) (hw a).2), h.2.1.sub h.2.2⟩)
    (fun a => (hl a).sub (hm a)) (tendsto_const_nhds.sub hu) (hg.sub hs.hasSum)
  exact (le_antisymm h1 (by linarith only [h2])) ▸ hs.hasSum

end
end IsingStability.Stopped
