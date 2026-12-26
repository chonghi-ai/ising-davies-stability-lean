import PathSets
import PathRun

/-!
# Local geometry and the two scans of a word for Lemma 4.8

Distance is always measured on the target graph. The event is formulated
with a lower bound on distance, so that radius zero includes the source.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {C S E V : Type} {D n : ℕ}

structure SpeedGeometry (g : ShellGraph C S E) (D : ℕ) where
  dist : C ⊕ S → C ⊕ S → ℕ
  near : C ⊕ S → Finset (C ⊕ S)
  zero : ∀ x, dist x x = 0
  degree : ∀ x, (near x).card ≤ D
  hop : ∀ (i : Inner g) y, y ∈ innerNbr g i → y ∈ near i.val ∧ i.val ∈ near y
  step : ∀ x y z, y ∈ near x → dist x z ≤ dist y z + 1

def farFrom {X : Type} (dist : X → X → ℕ) (x : X) (ℓ : ℕ) (U : Set X) : Prop :=
  ∃ z ∈ U, ℓ ≤ dist x z

def scanReach (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (rev : Bool) (a : Fin n → Toss V s) (x : C ⊕ S) : Set (C ⊕ S) :=
  if rev then backCone g ψ s a {x} else infection g ψ s a {x}

def scanWord {Ω : Type} (rev : Bool) (t : Ω) (a : Fin n → Ω) : Fin (n+1) → Ω :=
  if rev then Fin.snoc a t else Fin.cons t a

def scanSite {X : Type} (rev : Bool) (x y : X) : X := if rev then x else y

def scanFar {g : ShellGraph C S E} (G : SpeedGeometry g D) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (rev : Bool) (x : C ⊕ S) (ℓ : ℕ) (a : Fin n → Toss V s) : Prop :=
  farFrom G.dist x ℓ (scanReach g ψ s rev a x)

theorem farFrom_iff {X : Type} (dist : X → X → ℕ) (x : X) (ℓ : ℕ) (U : Set X) :
    farFrom dist x ℓ U ↔ ¬ U ⊆ {z | dist x z < ℓ} := by
  constructor
  · rintro ⟨z,hz,hl⟩ h
    exact hl.not_gt (h hz)
  · intro h
    by_contra hf
    exact h (fun z hz => lt_of_not_ge fun he => hf ⟨z,hz,he⟩)

end
end IsingStability.Stopped
