import BallIndex
import GlobalCut
import PropagationMatrix

/-!
# The Davies sum in a fixed torus basis

The energy loss used in a jump is local to the closed neighbourhood.
The global site operator agrees with the conjugate of the physical
operator in any centre's chart. The sum is independent of the cut.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem siteOp_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A ≃ A) (g : B ≃ B) (s : A → Bool) (u : B → Bool)
    (a : A → ℝ) (b : B → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : ∀ x, e (f x) = g (e x)) (hs : ∀ x, s x = u (e x)) (ha : ∀ x, a x = b (e x)) :
    relabelOp e (siteOp f s a r κ) = siteOp g u b r κ := by
  apply LinearMap.ext
  intro M
  ext x y
  simp only [relabelOp_eval, relabelBlock_apply, siteOp_apply, Equiv.symm_symm, hs, ha, hf,
    Equiv.apply_symm_apply]

variable {d L : ℕ} (J h β κ : ℝ)

def torusLoss (i : TorusSite d L) (σ : Spin (TorusSite d L)) : ℝ :=
  isingLoss (σ i) (graphField torusNbr J h i σ)

theorem torusLoss_local (i : TorusSite d L) (σ τ : Spin (TorusSite d L))
    (he : ∀ k ∈ closedNbr i, σ k = τ k) : torusLoss J h i σ = torusLoss J h i τ := by
  unfold torusLoss graphField
  have hs : (∑ k ∈ torusNbr i, spinSign (σ k)) = ∑ k ∈ torusNbr i, spinSign (τ k) :=
    Finset.sum_congr rfl fun k hk => congrArg spinSign (he k (Finset.mem_insert_of_mem hk))
  rw [hs, he i (Finset.mem_insert_self _ _)]

def torusSiteGen (i : TorusSite d L) : EndBlock (Spin (TorusSite d L)) :=
  siteOp (fullFlip i) (fun σ => σ i) (torusLoss J h i) (isingRate β) κ

theorem torusSiteGen_gkls (hk : 0 ≤ κ) (i : TorusSite d L) :
    IsGKLS (torusSiteGen J h β κ i) := by
  apply siteOp_gkls _ _ _ _ _ (fullFlip_involutive i) _ (fun w => (isingRate_pos β w).le) hk
  intro σ
  exact Function.update_self _ _ _

theorem torusSiteGen_dual (i : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) O =
      heisenbergSite (fullFlip i) (fun σ => σ i) (torusLoss J h i) (isingRate β) κ O := by
  apply observableDual_site _ _ _ _ _ (fullFlip_involutive i)
  intro σ
  exact Function.update_self _ _ _

section Charts

theorem torus_physicalLoss (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (i : ChartSite (torusDepth j) R)
    (x : Basis3 (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
      (ExteriorAt (torusDepth j) R)) :
    physicalLoss (torusShell d L hL j R) J h i x =
      torusLoss J h (depthChart (torusDepth j) R i) (torusChart j R x) := by
  have he : torusChart j R x ∘ depthChart (torusDepth j) R = chart3 _ _ _ x := by
    funext k
    rw [Function.comp_apply, torusChart, ballChart_apply, Equiv.symm_apply_apply]
  rw [physicalLoss_field, torusLoss, ← graphField_chart (torusDepth j) R torusNbr,
    he, torusChart, ballChart_apply, Equiv.symm_apply_apply]
  rfl

theorem relabel_torus_site (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (i : ChartSite (torusDepth j) R) :
    relabelOp (torusChart j R) (physicalSite (torusShell d L hL j R) J h β κ i) =
      torusSiteGen J h β κ (depthChart (torusDepth j) R i) := by
  exact siteOp_relabel _ _ _ _ _ _ _ _ _ (ballChart_flip _ i)
    (fun x => by rw [torusChart, ballChart_apply, Equiv.symm_apply_apply])
    (torus_physicalLoss J h hL j R i)

end Charts

theorem relabel_torus_sites (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ) (J h β κ : ℝ) :
    relabelOp (torusChart j R) (∑ i, physicalSite (torusShell d L hL j R) J h β κ i) =
      ∑ i, torusSiteGen J h β κ i := by
  rw [relabelOp, map_sum]
  exact Fintype.sum_equiv (depthChart (torusDepth j) R) _ _
    (relabel_torus_site J h β κ hL j R)

end
end IsingStability.Stopped
