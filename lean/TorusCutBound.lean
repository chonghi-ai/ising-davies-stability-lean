import BallIndex
import ChartStop

/-!
# One cut in the common torus basis

The local cost uses the evolution of the original unpinched input.
It suffices to know a pointwise envelope on the ball of the given centre.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L b : ℕ}

def torusPinch (j : TorusSite d L) (R : ℕ) (O : Block (Spin (TorusSite d L))) :=
  globalPinch (depthChart (torusDepth j) R) O

def torusCutFlow (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (j : TorusSite d L) (t : ℝ) (O : Block (Spin (TorusSite d L))) :=
  chartEvolution (depthChart (torusDepth j) R)
    (cutGen (torusShell d L hL j R) J h β κ (cutPerturbation (torusDepth j) R P K ε)) t O

abbrev CutFamily (d L : ℕ) := TorusSite d L → ℝ →
  Block (Spin (TorusSite d L)) → Block (Spin (TorusSite d L))

def cutResponse (F : CutFamily d L) (R : ℕ) (T : ℝ)
    (O : Block (Spin (TorusSite d L))) (j : TorusSite d L) :=
  fullX j (F j T (torusPinch j R O))

structure SiteStopBound (F : CutFamily d L) (j : TorusSite d L) (R : ℕ) (T u : ℝ)
    (O : Block (Spin (TorusSite d L))) : Prop where
  globalBound :
    cutResponse F R T O j ≤
      (∑ k ∈ geoBall j (R-2), coreWeight d R T u (torusDepth j k) * fullX k O) +
        speedTerm d (R-1) T * (2 * ‖O‖)
  localBound : ∀ B : TorusSite d L → ℝ, (∀ k, 0 ≤ B k) →
    (∀ t ∈ Set.Icc 0 T, ∀ k ∈ geoBall j R, fullQ k (F j t O) ≤ B k) →
    cutResponse F R T O j ≤
      (∑ k ∈ geoBall j (R-2), coreWeight d R T u (torusDepth j k) * fullX k O) +
        speedTerm d (R-1) T * ∑ k ∈ geoBall j R, B k

theorem torus_site_stop (hd : 0 < d) (j : TorusSite d L) (R : ℕ)
    (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian) :
    SiteStopBound (torusCutFlow (by omega) R J h β κ ε P K) j R T
      (uTorus d b (by omega) J h β T) O := by
  have hL : 3 ≤ L := by omega
  let e := depthChart (torusDepth j) R
  let D := cutPerturbation (torusDepth j) R P K ε
  let O' := relabelBlock (torusChart j R).symm O
  have hD := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  have H := torus_center_oscillation hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK
    T hT O' (relabelBlock_hermitian _ hO)
  have HH := chart_stop_transfer e (torusSpeedGeometry hL j R) J h β κ D T _
    (centerCore j R hr) O hk hD H
  constructor
  · rw [← torus_liveBudget_eq hL j R hr]
    exact HH.1
  · intro B hB hp
    rw [← torus_liveBudget_eq hL j R hr, ← chart_ball_sum j R B]
    apply HH.2 B hB
    intro t ht i
    apply hp t ht
    rw [mem_geoBall]
    cases i with
    | inl c => exact (Nat.le_add_right _ 2).trans c.property
    | inr s => exact s.property.2

end
end IsingStability.Stopped
