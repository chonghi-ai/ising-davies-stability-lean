import Lemma46

/-!
# Infection, backward dependence and label predicates for Lemma 4.7

Sites of the ball are indexed by C ⊕ S. A comparison letter may refer
to a site outside the ball or on its outer layer. Such a letter has no
interior selection. Its effect on the classical comparison chain is retained.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

abbrev Live (C S : Type) := Good (Spin C) (Spin S)

variable {C S E V : Type} (g : ShellGraph C S E)

def innerNbr (i : Inner g) : Set (C ⊕ S) := {k | Sum.inl k ∈ g.N (.inl i.val)}

def innerMap (ψ : C ⊕ S ↪ V) : Inner g ↪ V where
  toFun i := ψ i.val
  inj' := fun _ _ h => Subtype.ext (ψ.injective h)

def selected (ψ : C ⊕ S ↪ V) : Option V → Option (Inner g)
  | none => none
  | some v => Function.extend (innerMap g ψ) some (fun _ => none) v

def infect (i : Option (Inner g)) (U : Set (C ⊕ S)) : Set (C ⊕ S) :=
  match i with
  | none => U
  | some j => {k | k ∈ U ∨ k = j.val ∧ ∃ l ∈ innerNbr g j, l ∈ U}

def depend (i : Option (Inner g)) (K : Set (C ⊕ S)) : Set (C ⊕ S) :=
  match i with
  | none => K
  | some j => {k | k ∈ K ∨ j.val ∈ K ∧ k ∈ innerNbr g j}

def coreOnly (U : Set (C ⊕ S)) : Prop := ∀ s : S, Sum.inr s ∉ U

def diffSites (x y : Label C S) : Set (C ⊕ S) := {i | bit i x ≠ bit i y}

def betweenOn (ψ : C ⊕ S ↪ V) (K : Set (C ⊕ S)) (lo hi : Spin V) (x : Label C S) : Prop :=
  ∀ i ∈ K, lo (ψ i) ≤ bit i x ∧ bit i x ≤ hi (ψ i)

def pairBetween (ψ : C ⊕ S ↪ V) (K : Set (C ⊕ S)) (lo hi : Spin V) (x : Live C S) : Prop :=
  betweenOn ψ K lo hi (incl x).1 ∧ betweenOn ψ K lo hi (incl x).2

def matchesBall (ψ : C ⊕ S ↪ V) (p : Inner g → Label C S → ℝ)
    (q : V → Spin V → ℝ) : Prop :=
  ∀ i : Inner g, ∀ σ, q (ψ i.val) σ = p i (splitSpin C S (σ ∘ ψ))

theorem pairBetween_agree (ψ : C ⊕ S ↪ V) (K : Set (C ⊕ S)) (lo hi : Spin V)
    (x : Live C S) (hx : pairBetween ψ K lo hi x)
    (k : C ⊕ S) (hk : k ∈ K) (he : hi (ψ k) = lo (ψ k)) :
    bit k (incl x).1 = bit k (incl x).2 := by
  have ha := hx.1 k hk
  have hb := hx.2 k hk
  rw [he] at ha hb
  exact (le_antisymm ha.2 ha.1).trans (le_antisymm hb.2 hb.1).symm

end
end IsingStability.Stopped
