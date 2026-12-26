import Lemma43
import LocalPerturbation
import TorusShell

/-!
# From the uncut list of local terms to the torus instance

An index a specifies both its support P a and a generator on exactly those
spins. Only terms entirely outside the closed ball survive the cut. Terms
need not commute and different supports may intersect one another.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Classical
noncomputable section

section Cut
variable {X I : Type} (δ : X → ℕ) (R : ℕ) (P : I → X → Prop)

abbrev Survives (a : I) := ∀ x, P a x → R < δ x

theorem survives_iff (a : I) :
    Survives δ R P a ↔ ¬ ∃ x, P a x ∧ δ x ≤ R := by
  simp [Survives]

abbrev Kept := {a : I // Survives δ R P a}

def outsideSupport (a : Kept δ R P) (e : ExteriorAt δ R) : Prop := P a.val e.val

/-- Every retained support is the same finite set after changing charts. -/
def supportChange (a : Kept δ R P) :
    {x : X // P a.val x} ≃ {e : ExteriorAt δ R // outsideSupport δ R P a e} where
  toFun x := ⟨⟨x.val, a.property x.val x.property⟩, x.property⟩
  invFun e := ⟨e.val.val, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (K : ∀ a, EndBlock (Spin {x : X // P a x}))

def outsideTerm (a : Kept δ R P) : EndBlock (Spin {e // outsideSupport δ R P a e}) :=
  relabelOp (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool)) (K a.val)

variable [Fintype I] (ε : ℝ) [Fintype X] [DecidableEq X] [∀ a, DecidablePred (P a)]

def cutPerturbation : EndBlock (Spin (ExteriorAt δ R)) :=
  localRetained ε (outsideSupport δ R P) (outsideTerm δ R P K)

theorem cutPerturbation_gkls
    (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) :
    IsGKLS (cutPerturbation δ R P K ε) := by
  apply localRetained_gkls _ _ _ he
  intro a
  exact (hK a.val).relabel (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool))

end Cut

variable {d L : ℕ} (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ) (J h β κ ε : ℝ)
  {I : Type} [Fintype I] (P : I → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]

/-- The common evolution on the torus, starting from the original list
of local terms, without assuming positivity or trace preservation of a flow. -/
theorem torus_common_flow (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (t : ℝ) (ht : 0 ≤ t) :
    let g := torusShell d L hL j R
    let A := cutPerturbation (torusDepth j) R P K ε
    let F := sharedFlow g J h β κ A
    ∀ y, (∑ s, matrixTrace _ (F t y s)) = ∑ s, matrixTrace _ (y s) ∧
      ((∀ s, psd (y s)) → ∀ s, psd (F t y s)) := by
  have hg := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  intro g A F y
  exact ⟨sharedFlow_trace g J h β κ A hk hg t ht y,
    sharedFlow_pos g J h β κ A hk hg t ht y⟩

/-- Lemma 4.4 for the actual torus and all local terms disjoint from B.
The entire cut, the disjoint support test, and both generators are explicit. -/
theorem torus_marginals (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (y : Good (Spin (CoreAt (torusDepth j) R)) (Spin (LayersAt (torusDepth j) R)) →
      Block (Spin (ExteriorAt (torusDepth j) R))) :
    let g := torusShell d L hL j R
    let A := cutPerturbation (torusDepth j) R P K ε
    let G₁ := singleL g J h β κ A
    let D := commonD g J h β κ A
    let put := fun i : Inner g => writeSpin i.val
    let Q := jointGen (pBall g J h β) put D
    let out := exitMap (pBall g J h β) put D
    G₁ (goodLeft _ _ _ y) = push Prod.fst (Q y) ∧
    G₁ (goodRight _ _ _ y) = push Prod.snd (Q y) ∧
    (∑ x, matrixTrace _ (Q y x)) = 0 ∧
    ((∀ u, psd (y u)) → ∀ e, psd (out y e)) :=
  physical_marginals (torusShell d L hL j R) J h β κ _ hk
    (cutPerturbation_gkls (torusDepth j) R P K ε he hK) y

end
end IsingStability.Stopped
