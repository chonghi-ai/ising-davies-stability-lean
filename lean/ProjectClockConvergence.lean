import ProjectClockTower

/-!
# Convergence of the probability of a discrete event

Lower estimates use finite subsums. Subtracting from a summable envelope
provides the matching upper estimate on an arbitrary countable fibre.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A : Type} (f : ℕ → A → ℝ) (g : A → ℝ)

theorem clockSum_lower (hn : ∀ i a, 0 ≤ f i a)
    (hf : ∀ i, Summable (f i)) (hg : Summable g)
    (ht : ∀ a, Tendsto (fun i => f i a) atTop (𝓝 (g a))) (x : ℝ) (hx : x < ∑' a, g a) :
    ∀ᶠ i in atTop, x < ∑' a, f i a := by
  obtain ⟨s,hs⟩ := (hg.hasSum.eventually (lt_mem_nhds hx)).exists
  have h : Tendsto (fun i => ∑ a ∈ s, f i a) atTop (𝓝 (∑ a ∈ s, g a)) :=
    tendsto_finsetSum s (fun a _ => ht a)
  exact (h.eventually (lt_mem_nhds hs)).mono fun i hi =>
    lt_of_lt_of_le hi (sum_le_hasSum s (fun a _ => hn i a) (hf i).hasSum)

theorem clockSum_tendsto (w : A → ℝ) (hw : Summable w)
    (hn : ∀ i a, 0 ≤ f i a) (hb : ∀ i a, f i a ≤ w a)
    (ht : ∀ a, Tendsto (fun i => f i a) atTop (𝓝 (g a))) :
    Tendsto (fun i => ∑' a, f i a) atTop (𝓝 (∑' a, g a)) := by
  have hf (i : ℕ) := Summable.of_nonneg_of_le (hn i) (hb i) hw
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun a => ge_of_tendsto (ht a) (Eventually.of_forall (fun i => hn i a)))
    (fun a => le_of_tendsto (ht a) (Eventually.of_forall (fun i => hb i a))) hw
  refine tendsto_order.mpr ⟨clockSum_lower f g hn hf hg ht, ?_⟩
  intro x hx
  have h := clockSum_lower (fun i a => w a - f i a) (fun a => w a - g a)
    (fun i a => sub_nonneg.mpr (hb i a)) (fun i => hw.sub (hf i)) (hw.sub hg)
    (fun a => tendsto_const_nhds.sub (ht a)) ((∑' a, w a) - x) (by
      rw [hw.tsum_sub hg]
      exact sub_lt_sub_left hx _)
  apply h.mono
  intro i hi
  rw [hw.tsum_sub (hf i)] at hi
  linarith only [hi]

end
end IsingStability.Stopped

