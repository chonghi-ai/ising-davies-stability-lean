import BallCounting
import ChartOsc
import TorusOscillation

/-!
# Local charts and global balls

Identify the sites in the two local sums with the global torus balls of
radii `R - 2` and `R`. The chart for configurations then transports the
initial live budget to a sum of weighted one-site oscillations.
-/

set_option autoImplicit false

namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

def torusChart (j : TorusSite d L) (R : ℕ) :=
  ballChart (depthChart (torusDepth j) R)

theorem core_sum_ball (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (f : TorusSite d L → ℝ) :
    (∑ i : CoreAt (torusDepth j) R, f i.val) = ∑ k ∈ geoBall j (R - 2), f k := by
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [mem_geoBall]
    have hi := i.property
    omega
  · intro i _ i' _ he
    exact Subtype.ext he
  · intro k hk
    rw [mem_geoBall] at hk
    exact ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩

theorem chart_ball_sum (j : TorusSite d L) (R : ℕ) (f : TorusSite d L → ℝ) :
    (∑ i : CoreAt (torusDepth j) R ⊕ LayersAt (torusDepth j) R,
      f (depthChart (torusDepth j) R (.inl i))) = ∑ k ∈ geoBall j R, f k := by
  refine Finset.sum_bij (fun i _ => depthChart (torusDepth j) R (.inl i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro (i|i) _
    · rw [mem_geoBall]
      change torusDepth j i.val ≤ R
      have hi := i.property
      omega
    · rw [mem_geoBall]
      exact i.property.2
  · intro i _ i' _ he
    exact Sum.inl.inj ((depthChart (torusDepth j) R).injective he)
  · intro k hk
    rw [mem_geoBall] at hk
    by_cases h : torusDepth j k + 2 ≤ R
    · exact ⟨.inl ⟨k, h⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨.inr ⟨k, by omega⟩, Finset.mem_univ _, rfl⟩

theorem torus_liveBudget_eq (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R)
    (T u : ℝ) (O : Block (Spin (TorusSite d L))) :
    liveBudget (torusSpeedGeometry hL j R) T u (centerCore j R hr)
      (relabelBlock (torusChart j R).symm O) =
      ∑ k ∈ geoBall j (R - 2), coreWeight d R T u (torusDepth j k) * fullX k O := by
  refine Eq.trans ?_ (core_sum_ball j R hr (fun k => coreWeight d R T u (torusDepth j k) * fullX k O))
  unfold liveBudget
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusChart, chart_xOsc]
  rfl

end
end IsingStability.Stopped
