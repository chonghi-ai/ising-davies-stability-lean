import TorusCommonExterior
import CenterOscillation

/-!
# The single-centre operator bound on the actual target torus

The variational lemma removes both initial-data quantifiers from the
conclusion. The comparison side length is still independent of the
target side length.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem torus_center_oscillation {d L b : ℕ} (hd : 0 < d)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T)
    (O : Block (Basis3 (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
      (ExteriorAt (torusDepth j) R))) (hO : O.IsHermitian) :
    let g := torusShell d L (by omega) j R
    let G := torusSpeedGeometry (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let c := centerCore j R hr
    CenterOscillationBounds (g := g) G J h β κ B T (uTorus d b (by omega) J h β T) c O := by
  intro g G B c
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  have hu := (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
  refine center_oscillation_bounds G J h β κ B T _ c O hk hB hT hu hd hO ?_
  intro η v _ hv
  exact torus_center_trace_bounds hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT
    η (pureBlock v) (pureBlock_psd v) hv

end
end IsingStability.Stopped
