import ComparisonChart
import HeatBath
import GraphDavies

/-!
# Matching the comparison and ball heat-bath thresholds

The comparison configuration restricts to exactly the two classical
registers of the original ball. Every original label admits such an
extension. The comparison probabilities at interior sites coincide with
the original thresholds for all interior sites simultaneously.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L b : ℕ}

theorem comparisonSite_field (j x : TorusSite d L) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (hx : torusDepth j x ≤ R)
    (J h : ℝ) (σ : Spin (TorusSite d b)) :
    graphField torusNbr J h (comparisonSite (by omega) j x) σ =
      graphField torusNbr J h x (σ ∘ comparisonSite (by omega) j) := by
  unfold graphField
  rw [← comparisonSite_nbr j x hl hb hx, Finset.sum_image (comparisonSite_injOn_nbr j x hb hx)]
  rfl

def comparisonBallEmbedding (j : TorusSite d L) (R : ℕ) (hb : 2*R+3 ≤ b) :
    CoreAt (torusDepth j) R ⊕ LayersAt (torusDepth j) R ↪ TorusSite d b where
  toFun i := comparisonSite (by omega) j (depthChart (torusDepth j) R (.inl i))
  inj' := by
    intro x y h
    have hxy (i : CoreAt (torusDepth j) R ⊕ LayersAt (torusDepth j) R) :
        torusDepth j (depthChart (torusDepth j) R (.inl i)) ≤ R+1 := by
      rcases i with c | s
      · change torusDepth j c.val ≤ R+1
        have := c.property
        omega
      · change torusDepth j s.val ≤ R+1
        exact s.property.2.trans (Nat.le_succ R)
    exact Sum.inl.inj ((depthChart (torusDepth j) R).injective
      (comparisonSite_injOn j hb (hxy x) (hxy y) h))

def comparisonRestriction (j : TorusSite d L) (R : ℕ) (hb : 2*R+3 ≤ b)
    (σ : Spin (TorusSite d b)) :
    Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R) :=
  splitSpin _ _ (σ ∘ comparisonBallEmbedding j R hb)

theorem comparisonRestriction_surjective (j : TorusSite d L) (R : ℕ) (hb : 2*R+3 ≤ b) :
    Function.Surjective (comparisonRestriction j R hb) := by
  intro y
  let e := comparisonBallEmbedding j R hb
  let x := (splitSpin _ _).symm y
  let σ := Function.extend e x (fun _ => false)
  have hx : σ ∘ e = x := funext (fun i => e.injective.extend_apply x (fun _ => false) i)
  refine ⟨σ, ?_⟩
  change splitSpin _ _ (σ ∘ e) = y
  rw [hx]
  exact Equiv.apply_symm_apply _ y

theorem comparisonEmbedding_prob (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β : ℝ)
    (σ : Spin (TorusSite d b)) (i : Inner (torusShell d L hL j R)) :
    torusProb J h β (comparisonEmbedding hL j R hl hb i) σ =
      pBall (torusShell d L hL j R) J h β i (comparisonRestriction j R hb σ) := by
  let v := depthChart (torusDepth j) R (.inl i.val)
  have hv : torusDepth j v < R := i.property
  let τ : Spin (TorusSite d L) := σ ∘ comparisonSite (by omega) j
  let e := chart3 (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
    (ExteriorAt (torusDepth j) R)
  let y := τ ∘ depthChart (torusDepth j) R
  apply congrArg (isingProb β)
  change graphField torusNbr J h (comparisonSite (by omega) j v) σ =
    ballField (torusShell d L hL j R) J h i (e.symm y).1
  rw [comparisonSite_field j v R hl hb hv.le, ← inner_field_eq, Equiv.apply_symm_apply]
  exact (graphField_chart (torusDepth j) R torusNbr J h (.inl i.val) τ).symm

/-- Every ball label is realized on the comparison torus, using a single
extension for all sites and all numerical parameters. -/
theorem comparisonEmbedding_realizes (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (y : Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)) :
    ∃ σ : Spin (TorusSite d b), comparisonRestriction j R hb σ = y ∧
      ∀ (J h β : ℝ) (i : Inner (torusShell d L hL j R)),
        torusProb J h β (comparisonEmbedding hL j R hl hb i) σ =
          pBall (torusShell d L hL j R) J h β i y := by
  obtain ⟨σ,rfl⟩ := comparisonRestriction_surjective j R hb y
  exact ⟨σ,rfl,fun J h β => comparisonEmbedding_prob hL j R hl hb J h β σ⟩

end
end IsingStability.Stopped
