import TorusDavies
import SupportPatch

/-!
# A closed-neighbourhood generator for each Davies site

The local frequency can be computed by filling all spectator sites
with false. This gives a genuine local generator whose tensor extension
agrees entrywise with the global site, including off-diagonal entries.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Restriction

variable {V : Type} (P : V → Prop) [DecidablePred P]

theorem supportPatch_restrict (σ : Spin V) :
    supportPatch P σ (fun k => σ k.val) = σ :=
  (supportSplit P).symm_apply_apply σ

variable [DecidableEq V]

omit [DecidablePred P] in
theorem fullFlip_inside_restrict (i : V) (hi : P i) (σ : Spin V) :
    fullFlip (⟨i, hi⟩ : {k // P k}) (fun k => σ k.val) =
      (fun k => fullFlip i σ k.val) := by
  funext k
  by_cases he : k.val = i
  · have hk : k = ⟨i, hi⟩ := Subtype.ext he
    subst k
    simp [fullFlip]
  · have hk : k ≠ ⟨i, hi⟩ := fun he' => he (congrArg Subtype.val he')
    simp [fullFlip, he, hk]

theorem supportPatch_inside_flip (i : V) (hi : P i) (σ : Spin V) :
    supportPatch P σ (fun k => fullFlip i σ k.val) = fullFlip i σ := by
  funext k
  by_cases hk : P k
  · exact supportPatch_pos P σ _ k hk
  · rw [supportPatch_neg P σ _ k hk]
    have hne : k ≠ i := fun he => hk (he.symm ▸ hi)
    exact (Function.update_of_ne hne _ _).symm

end Restriction

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

def localLoss (u : Spin {k // k ∈ closedNbr i}) : ℝ :=
  torusLoss J h i (supportPatch (fun k => k ∈ closedNbr i) (fun _ => false) u)

theorem localLoss_restrict (σ : Spin (TorusSite d L)) :
    localLoss J h i (fun k => σ k.val) = torusLoss J h i σ := by
  apply torusLoss_local
  intro k hk
  exact supportPatch_pos (fun l => l ∈ closedNbr i) _ _ k hk

def localSiteGen : EndBlock (Spin {k // k ∈ closedNbr i}) :=
  let j : {k // k ∈ closedNbr i} := ⟨i, Finset.mem_insert_self _ _⟩
  siteOp (fullFlip j) (fun u => u j) (localLoss J h i) (isingRate β) κ

theorem localSiteGen_gkls (hk : 0 ≤ κ) : IsGKLS (localSiteGen J h β κ i) := by
  unfold localSiteGen
  apply siteOp_gkls _ _ _ _ _ (fullFlip_involutive _) _ (fun w => (isingRate_pos β w).le) hk
  intro σ
  exact Function.update_self _ _ _

theorem torusSiteGen_eq_onSupport :
    torusSiteGen J h β κ i =
      onSupport (fun k => k ∈ closedNbr i) (localSiteGen J h β κ i) := by
  apply LinearMap.ext
  intro M
  ext σ τ
  have hi : i ∈ closedNbr i := Finset.mem_insert_self _ _
  simp only [onSupport_patch, torusSiteGen, localSiteGen, siteOp_apply, Matrix.of_apply,
    fullFlip_inside_restrict (fun k => k ∈ closedNbr i) i hi, localLoss_restrict,
    supportPatch_inside_flip (fun k => k ∈ closedNbr i) i hi, supportPatch_restrict]

theorem torusSiteGen_local (J h β κ : ℝ) (hk : 0 ≤ κ) (i : TorusSite d L) :
    ∃ D : EndBlock (Spin {k // k ∈ closedNbr i}),
      IsGKLS D ∧ torusSiteGen J h β κ i = onSupport (fun k => k ∈ closedNbr i) D :=
  ⟨localSiteGen J h β κ i, localSiteGen_gkls J h β κ i hk,
    torusSiteGen_eq_onSupport J h β κ i⟩

end
end IsingStability.Stopped
