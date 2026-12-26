import SiteLocality
import SupportPatch

/-!
# Lemma 2.1(c,d) in the full torus basis

Diagonal observables follow the one-site Glauber rule. On the state
side only the spins in the closed neighbourhood are fixed. All spectator
matrix elements are retained, including off-diagonal coherences.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

theorem torusSite_diagonal (f : Spin (TorusSite d L) → ℂ) :
    observableDual (torusSiteGen J h β κ i) (Matrix.diagonal f) =
      Matrix.diagonal (fun σ => isingRate β (torusLoss J h i σ) •
        (f (fullFlip i σ) - f σ)) := by
  ext σ τ
  rw [torusSiteGen_entry]
  by_cases hστ : σ = τ
  · subst τ
    simp [add_self_div_two, smul_sub]
  · have hne : fullFlip i σ ≠ fullFlip i τ := (fullFlip i).injective.ne hστ
    simp [Matrix.diagonal_apply_ne _ hστ, Matrix.diagonal_apply_ne _ hne]

def nbrCenter : {k // k ∈ closedNbr i} := ⟨i, Finset.mem_insert_self _ _⟩

def nbrRestriction (σ : Spin (TorusSite d L)) : Spin {k // k ∈ closedNbr i} :=
  fun k => σ k.val

def nbrExterior (σ : Spin (TorusSite d L)) : Spin {k // k ∉ closedNbr i} :=
  fun k => σ k.val

theorem nbrRestriction_flip (σ : Spin (TorusSite d L)) :
    nbrRestriction i (fullFlip i σ) = fullFlip (nbrCenter i) (nbrRestriction i σ) := by
  funext k
  by_cases hk : k = nbrCenter i
  · subst k
    change Function.update σ i (!(σ i)) i =
      Function.update (nbrRestriction i σ) (nbrCenter i) (!(σ i)) (nbrCenter i)
    rw [Function.update_self, Function.update_self]
  · have hne : k.val ≠ i := fun he => hk (Subtype.ext he)
    change Function.update σ i (!(σ i)) k.val =
      Function.update (nbrRestriction i σ) (nbrCenter i) (!(σ i)) k
    rw [Function.update_of_ne hne, Function.update_of_ne hk]
    rfl

theorem nbrExterior_flip (σ : Spin (TorusSite d L)) :
    nbrExterior i (fullFlip i σ) = nbrExterior i σ :=
  fullFlip_outside_restrict (fun k => k ∉ closedNbr i) i
    (fun hn => hn (Finset.mem_insert_self _ _)) σ

/-- The complement of the neighbourhood can be filled arbitrarily. -/
def nbrLoss (η : Spin {k // k ∈ closedNbr i}) : ℝ :=
  torusLoss J h i (supportPatch (fun k => k ∈ closedNbr i) (fun _ => false) η)

theorem torusLoss_restrict (σ : Spin (TorusSite d L)) :
    torusLoss J h i σ = nbrLoss J h i (nbrRestriction i σ) := by
  apply torusLoss_local
  intro k hk
  exact (supportPatch_pos (fun k => k ∈ closedNbr i) (fun _ => false)
    (nbrRestriction i σ) k hk).symm

variable (η : Spin {k // k ∈ closedNbr i}) (ρ : Block (Spin {k // k ∉ closedNbr i}))

/-- The neighbourhood basis projector tensored with an arbitrary spectator matrix. -/
def nbrBasis : Block (Spin (TorusSite d L)) :=
  Matrix.of fun σ τ => if nbrRestriction i σ = η ∧ nbrRestriction i τ = η
    then ρ (nbrExterior i σ) (nbrExterior i τ) else 0

theorem nbrBasis_flip (σ τ : Spin (TorusSite d L)) :
    nbrBasis i η ρ (fullFlip i σ) (fullFlip i τ) =
      nbrBasis i (fullFlip (nbrCenter i) η) ρ σ τ := by
  simp only [nbrBasis, Matrix.of_apply, nbrRestriction_flip, nbrExterior_flip,
    (fullFlip_involutive (nbrCenter i)).eq_iff]

theorem nbrBasis_match (σ τ : Spin (TorusSite d L))
    (he : nbrRestriction i σ = η ∧ nbrRestriction i τ = η) :
    σ i = τ i ∧ torusLoss J h i σ = nbrLoss J h i η ∧ torusLoss J h i τ = nbrLoss J h i η := by
  rw [torusLoss_restrict J h i σ, torusLoss_restrict J h i τ, he.1, he.2]
  exact ⟨congrFun (he.1.trans he.2.symm) (nbrCenter i), rfl, rfl⟩

theorem nbrBasis_gain (σ τ : Spin (TorusSite d L)) :
    (if σ i = τ i ∧ torusLoss J h i σ = torusLoss J h i τ then
      isingRate β (torusLoss J h i σ) • nbrBasis i η ρ σ τ else 0) =
      isingRate β (nbrLoss J h i η) • nbrBasis i η ρ σ τ := by
  by_cases he : nbrRestriction i σ = η ∧ nbrRestriction i τ = η
  · obtain ⟨hs,hl,hr⟩ := nbrBasis_match J h i η σ τ he
    rw [hs, hl, hr, ite_eq_left ⟨rfl, rfl⟩]
  · simp [nbrBasis, he]

theorem torusSite_basis :
    torusSiteGen J h β κ i (nbrBasis i η ρ) =
      isingRate β (nbrLoss J h i η) •
        (nbrBasis i (fullFlip (nbrCenter i) η) ρ - nbrBasis i η ρ) := by
  ext σ τ
  rw [torusSiteGen, siteOp_apply, nbrBasis_gain, nbrBasis_flip, Matrix.smul_apply,
    Matrix.sub_apply, smul_sub]
  by_cases he : nbrRestriction i σ = η ∧ nbrRestriction i τ = η
  · obtain ⟨hs,hl,hr⟩ := nbrBasis_match J h i η σ τ he
    rw [hs, hl, hr, add_self_div_two, ite_eq_left rfl, zero_smul, sub_zero]
  · have hz : nbrBasis i η ρ σ τ = 0 := ite_eq_right he
    rw [hz, smul_zero, smul_zero, smul_zero, sub_zero]

end
end IsingStability.Stopped
