import ClockLawProject

/-!
# Finite-window bounds for the exact limit

For one fixed window the same two cylinder events bound every sufficiently
large torus. No infinite probability space is required to pass to the limit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ}

theorem finiteGraphic_torus (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 ≤ t) (R c : ℕ) (hc : 2*R+3 ≤ c) :
    finiteGraphic d J h β false t R ≤ sideGap d J h β t c ∧
      sideGap d J h β t c ≤ finiteGraphic d J h β true t R := by
  let b := 2*R+3
  let A := TorusSite d b
  let B := TorusSite d c
  let j : A := fun _ => ⟨0,by unfold b; omega⟩
  let φ : A → B := comparisonSite (by omega) j
  let p : A → Spin A → ℝ := torusProb J h β
  let q : B → Spin B → ℝ := torusProb J h β
  let s := heatThresholds p
  let e := matchedClock φ (torusDepth j) (R+1) (comparisonSite_injOn j hc)
  let f : B ↪ A ⊕ B := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  have hl (x : A) (hx : torusDepth j x < R+1) (τ : Spin B) :
      p x (τ ∘ φ) = q (φ x) τ :=
    comparison_prob_of_local j x R le_rfl hc (by omega) J h β _ τ (fun _ _ => rfl)
  have hq (i : B) (τ : Spin B) : q i τ ∈ s := by
    let τ' := τ ∘ torusTranslation (φ j) i
    have hj := hl j (by rw [torusDepth_self]; omega) τ'
    have he := torusProb_translation (φ j) i J h β (φ j) τ
    rw [torusTranslation_here] at he
    rw [show q i τ = p j (τ' ∘ φ) from (hj.trans he).symm]
    exact heatThresholds_mem p _ _
  rw [sideGap_eq _ _ _ _ _ _ (by omega), uTorus_eq _ J h β t (φ j)]
  exact projected_cylinder_sandwich e f s p q (torusDepth j) (R+1) φ
    (fun x hx => ite_eq_left hx.le) hl (heatThresholds_bounds p (torusProb_mem J h β))
    (heatThresholds_one p) hq (torusProb_mono J h β hJ hβ) j t ht

theorem finiteGraphic_sandwich (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (_hR : 1 ≤ R) :
    finiteGraphic d J h β false t R ≤ uInfinity d J h β t ∧
      uInfinity d J h β t ≤ finiteGraphic d J h β true t R := by
  have hz := (torus_limit hd J h β hJ hβ t ht).2
  constructor
  · apply ge_of_tendsto hz
    filter_upwards [eventually_ge_atTop (2*R+3)] with c hc
    exact (finiteGraphic_torus (d := d) J h β hJ hβ t ht R c hc).1
  · apply le_of_tendsto hz
    filter_upwards [eventually_ge_atTop (2*R+3)] with c hc
    exact (finiteGraphic_torus (d := d) J h β hJ hβ t ht R c hc).2

end
end IsingStability.Stopped

