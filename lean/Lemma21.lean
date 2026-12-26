import DaviesBasis
import DaviesSupport
import TorusDefect

/-!
# Local identities for the Davies generator

The generator acts on states. Its trace dual gives the observable
identities and the map norm on the full system.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

structure LocalIdentities : Prop where
  localGKLS : ∃ D : EndBlock (Spin {k // k ∈ closedNbr i}), IsGKLS D ∧
    torusSiteGen J h β κ i = onSupport (fun k => k ∈ closedNbr i) D
  norm : inducedNorm (observableDual (torusSiteGen J h β κ i)) ≤ 2 + 2 * κ
  commutes : ∀ k O, observableDual (torusSiteGen J h β κ i) (spinAd k true O) =
    spinAd k true (observableDual (torusSiteGen J h β κ i) O)
  diagonal : ∀ f : Spin (TorusSite d L) → ℂ,
    observableDual (torusSiteGen J h β κ i) (Matrix.diagonal f) =
      Matrix.diagonal (fun σ => isingRate β (torusLoss J h i σ) •
        (f (fullFlip i σ) - f σ))
  basis : ∀ η ρ, torusSiteGen J h β κ i (nbrBasis i η ρ) =
    isingRate β (nbrLoss J h i η) •
      (nbrBasis i (fullFlip (nbrCenter i) η) ρ - nbrBasis i η ρ)

theorem local_identities (hk : 0 ≤ κ) : LocalIdentities J h β κ i :=
  ⟨torusSiteGen_local J h β κ hk i, torusSite_inducedNorm J h β κ hk i,
    torusSite_Z_comm J h β κ i, torusSite_diagonal J h β κ i, torusSite_basis J h β κ i⟩

end
end IsingStability.Stopped
