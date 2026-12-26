import ComparisonField
import HeatBounds
import HeatTranslation

/-!
# The same finite midpoint law on both systems

The comparison torus supplies all the thresholds. The geometric extension
theorem ensures that even the interior probabilities on the original ball
occur in this finite set. Zero is the implicit left endpoint of Midpoint.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

def heatThresholds {V : Type} [Fintype V] [DecidableEq V] (q : V → Spin V → ℝ) : Finset ℝ :=
  insert 1 (Finset.univ.image (fun a : V × Spin V => q a.1 a.2))

theorem heatThresholds_one {V : Type} [Fintype V] [DecidableEq V] (q : V → Spin V → ℝ) :
    1 ∈ heatThresholds q := Finset.mem_insert_self _ _

theorem heatThresholds_mem {V : Type} [Fintype V] [DecidableEq V] (q : V → Spin V → ℝ)
    (i : V) (σ : Spin V) : q i σ ∈ heatThresholds q :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,σ), Finset.mem_univ _, rfl⟩)

theorem heatThresholds_bounds {V : Type} [Fintype V] [DecidableEq V] (q : V → Spin V → ℝ)
    (hq : ∀ i σ, q i σ ∈ Set.Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ heatThresholds q) :
    x ∈ Set.Icc (0:ℝ) 1 := by
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨⟨i,σ⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact hq i σ

variable {d L b : ℕ}

theorem ballThresholds_mem (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β : ℝ)
    (i : Inner (torusShell d L hL j R))
    (y : Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)) :
    pBall (torusShell d L hL j R) J h β i y ∈
      heatThresholds (torusProb (d := d) (b := b) J h β) := by
  obtain ⟨σ,_,hσ⟩ := comparisonEmbedding_realizes hL j R hl hb y
  rw [← hσ J h β i]
  exact heatThresholds_mem _ _ _

/-- The site-independent quantity in (2.4), using its semigroup definition. -/
def uTorus (d b : ℕ) (hb : 3 ≤ b) (J h β T : ℝ) : ℝ :=
  heatGap (torusProb J h β) T (fun _ : Fin d => (⟨0,by omega⟩ : Fin b))

theorem uTorus_eq (hb : 3 ≤ b) (J h β T : ℝ) (x : TorusSite d b) :
    uTorus d b hb J h β T = heatGap (torusProb J h β) T x :=
  heatGap_torus hb J h β T _ x

theorem uTorus_zero (d b : ℕ) (hb : 3 ≤ b) (J h β : ℝ) :
    uTorus d b hb J h β 0 = 1 := heatGap_zero _ _

theorem uTorus_mem (d b : ℕ) (hb : 3 ≤ b) (J h β T : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hT : 0 ≤ T) :
    uTorus d b hb J h β T ∈ Set.Icc (0:ℝ) 1 :=
  heatGap_mem _ _ (heatThresholds_bounds _ (torusProb_mem J h β)) (heatThresholds_one _)
    (heatThresholds_mem _) (torusProb_mono J h β hJ hβ) T hT _

theorem torus_disagreement_limit (hb : 3 ≤ b) (J h β T : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hT : 0 ≤ T) (x : TorusSite d b) :
    let q := torusProb (d := d) (b := b) J h β
    Tendsto (disagreement q (heatThresholds q) T x) atTop (nhds (uTorus d b hb J h β T)) := by
  rw [uTorus_eq hb J h β T x]
  exact disagreement_limit _ _ (heatThresholds_bounds _ (torusProb_mem J h β))
    (heatThresholds_one _) (heatThresholds_mem _) (torusProb_mono J h β hJ hβ) T hT x

end
end IsingStability.Stopped
