import PauliActions

/-!
# Local maps on arbitrary matrix entries

Patching a spin configuration on a support leaves the complementary
coordinates fixed. This gives the spectator rule also on off-diagonal
entries and proves commutation with both Pauli conjugations off support.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} (P : V → Prop) [DecidablePred P]

def supportPatch (σ : Spin V) (u : Spin {x // P x}) : Spin V :=
  (supportSplit P).symm ((supportSplit P σ).1, u)

theorem supportPatch_pos (σ : Spin V) (u : Spin {x // P x}) (x : V) (hx : P x) :
    supportPatch P σ u x = u ⟨x, hx⟩ := by
  change (supportSplit P (supportPatch P σ u)).2 ⟨x,hx⟩ = _
  rw [supportPatch, Equiv.apply_symm_apply]

theorem supportPatch_neg (σ : Spin V) (u : Spin {x // P x}) (x : V) (hx : ¬ P x) :
    supportPatch P σ u x = σ x := by
  change (supportSplit P (supportPatch P σ u)).1 ⟨x,hx⟩ = _
  rw [supportPatch, Equiv.apply_symm_apply]
  rfl

theorem onSupport_patch (K : EndBlock (Spin {x // P x})) (M : Block (Spin V))
    (σ τ : Spin V) :
    onSupport P K M σ τ =
      K (Matrix.of fun u v => M (supportPatch P σ u) (supportPatch P τ v))
        (fun i => σ i.val) (fun i => τ i.val) := rfl

variable [DecidableEq V]

omit [DecidablePred P] in
theorem fullFlip_outside_restrict (i : V) (hi : ¬ P i) (σ : Spin V) :
    (fun x : {x // P x} => fullFlip i σ x.val) = (fun x => σ x.val) := by
  funext x
  have hx : x.val ≠ i := fun he => hi (he ▸ x.property)
  exact Function.update_of_ne hx _ _

theorem supportPatch_flip (i : V) (hi : ¬ P i) (σ : Spin V) (u : Spin {x // P x}) :
    fullFlip i (supportPatch P σ u) = supportPatch P (fullFlip i σ) u := by
  funext x
  change Function.update (supportPatch P σ u) i (!(supportPatch P σ u i)) x = _
  rw [supportPatch_neg P σ u i hi]
  by_cases hx : P x
  · rw [Function.update_of_ne (show x ≠ i from fun he => hi (he ▸ hx)),
      supportPatch_pos _ _ _ x hx, supportPatch_pos _ _ _ x hx]
  · rw [supportPatch_neg _ _ _ x hx]
    by_cases he : x = i
    · subst x
      rw [Function.update_self]
      exact (Function.update_self i (!(σ i)) σ).symm
    · rw [Function.update_of_ne he, supportPatch_neg _ _ _ x hx]
      exact (Function.update_of_ne he _ _).symm

variable [Fintype V]

theorem support_disjoint_comm (K : EndBlock (Spin {i // P i})) (i : V) (hi : ¬ P i)
    (z : Bool) (O : Block (Spin V)) :
    onSupport P K (spinAd i z O) = spinAd i z (onSupport P K O) := by
  ext σ τ
  cases z
  · rw [spinAd_X_apply, onSupport_patch, onSupport_patch,
      fullFlip_outside_restrict P i hi σ, fullFlip_outside_restrict P i hi τ]
    simp only [spinAd_X_apply, supportPatch_flip P i hi]
  · rw [spinAd_Z_apply, onSupport_patch, onSupport_patch]
    simp only [spinAd_Z_apply, supportPatch_neg P _ _ i hi]
    split
    · rfl
    · rw [← Matrix.neg_apply, ← map_neg]
      rfl

end
end IsingStability.Stopped
