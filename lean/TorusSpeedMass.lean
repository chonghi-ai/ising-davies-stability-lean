import SpeedMass

/-!
# The actual cut operator in (4.11)–(4.13)

All the inputs come from the target torus, local GKLS data and the
comparison torus. The shared layers and all four scales are explicit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem torus_speed_mass_bounds {d L b : ℕ} (hd : 0 < d)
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
    let ψ := comparisonBallEmbedding j R hb
    let q := torusProb (d := d) (b := b) J h β
    let c := centerCore j R hr
    SpeedMassBounds G ψ (heatThresholds q) J h β (commonOp g J h β κ B)
      T (uTorus d b (by omega) J h β T) c (initialBlocks c η ρ) := by
  have hL : 3 ≤ L := by omega
  let g := torusShell d L hL j R
  let q := torusProb (d := d) (b := b) J h β
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  exact speed_mass_bounds (torusSpeedGeometry hL j R) (comparisonBallEmbedding j R hb)
    (heatThresholds q) J h β _ (common_gkls g J h β κ _ hk hB)
    (heatThresholds_bounds q (torusProb_mem J h β)) (heatThresholds_one q)
    (ballThresholds_mem hL j R hl hb J h β) hd T hT (centerCore j R hr) η ρ hρ htrace
    hJ hβ q (torus_matchesBall hL j R hl hb J h β) _
    (torus_disagreement_limit (by omega : 3 ≤ b) J h β T hJ hβ hT) hr
    (torusSpeedGeometry_layer hL j R)

end
end IsingStability.Stopped
