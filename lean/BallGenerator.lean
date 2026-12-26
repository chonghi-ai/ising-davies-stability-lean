import FixedVolume
import DaviesSupport
import RangeGeometry

/-!
# Restricted Davies generators in the full matrix algebra

Use the declared closed-neighbourhood supports for the transverse
jumps and single sites for dephasing. These support conventions give
the exact restriction in Section 7 for J > 0. For J = 0 the same
formula with declared supports still has the full-volume identity.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

def activeSites (A : Finset (TorusSite d L)) : Finset (TorusSite d L) :=
  A.filter fun i => closedNbr i ⊆ A

theorem mem_activeSites (A : Finset (TorusSite d L)) (i : TorusSite d L) :
    i ∈ activeSites A ↔ closedNbr i ⊆ A := by
  rw [activeSites, Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨h (Finset.mem_insert_self _ _),h⟩⟩

theorem activeSites_univ (d L : ℕ) :
    activeSites (Finset.univ : Finset (TorusSite d L)) = Finset.univ :=
  Finset.eq_univ_of_forall fun i => (mem_activeSites _ i).mpr (Finset.subset_univ _)

variable (J h β κ : ℝ)

theorem torusSiteGen_state_split (i : TorusSite d L) :
    torusSiteGen J h β κ i = torusSiteGen J h β 0 i +
      κ • dissipator (pauliZ (fun σ : Spin (TorusSite d L) => σ i)) := by
  have hs : ∀ σ : Spin (TorusSite d L), fullFlip i σ i = !(σ i) :=
    fun _ => Function.update_self _ _ _
  unfold torusSiteGen
  rw [siteOp_jump_representation _ (fun σ => σ i) _ _ κ (fullFlip_involutive i) hs,
    siteOp_jump_representation _ (fun σ => σ i) _ _ 0 (fullFlip_involutive i) hs,
    zero_smul, add_zero]

def ballRestriction (A : Finset (TorusSite d L)) : EndBlock (Spin (TorusSite d L)) :=
  (∑ i ∈ activeSites A, torusSiteGen J h β 0 i) +
    κ • ∑ i ∈ A, dissipator (pauliZ (fun σ : Spin (TorusSite d L) => σ i))

theorem ballRestriction_gkls (hk : 0 ≤ κ) (A : Finset (TorusSite d L)) :
    IsGKLS (ballRestriction J h β κ A) :=
  .add (.sum _ _ fun i _ => torusSiteGen_gkls J h β 0 le_rfl i)
    (.scale hk (.sum _ _ fun _ _ => .jump _))

theorem ballRestriction_univ (d L : ℕ) (J h β κ : ℝ) :
    ballRestriction J h β κ (Finset.univ : Finset (TorusSite d L)) =
      referenceGen d L J h β κ := by
  rw [ballRestriction, activeSites_univ, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (torusSiteGen_state_split J h β κ i).symm

theorem ballRestriction_full (x : TorusSite d L) {R : ℕ} (hR : d * (L/2) ≤ R) :
    ballRestriction J h β κ (geoBall x R) = referenceGen d L J h β κ := by
  rw [geoBall_all_of_diameter x hR, ballRestriction_univ]

end
end IsingStability.Stopped
