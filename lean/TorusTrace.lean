import TorusSpeedMass
import CenterTrace

/-!
# Single-centre trace estimates on the actual target torus

The local support list may overlap. No common propagation matrix is
assumed. The combined bound accepts a verified bound on the exit cost,
and the global bound uses only positivity and the operator norm.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem torus_center_trace_bounds {d L b : ℕ} (hd : 0 < d)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T)
    (η : Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R))
    (ρ : Block (Spin (ExteriorAt (torusDepth j) R))) (hρ : psd ρ)
    (htrace : matrixTrace _ ρ = 1) :
    let g := torusShell d L (by omega) j R
    let G := torusSpeedGeometry (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let c := centerCore j R hr
    CenterTraceBounds (g := g) G J h β κ B T (uTorus d b (by omega) J h β T) c η ρ := by
  have hm := torus_speed_mass_bounds hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT η ρ hρ htrace
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  exact center_trace_bounds (torusSpeedGeometry (by omega) j R) J h β κ _ T _
    (centerCore j R hr) η ρ hk hB hT hρ hm

end
end IsingStability.Stopped
