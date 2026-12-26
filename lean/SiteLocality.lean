import TorusDavies
import PauliTwirl

/-!
# Locality of one Davies site in the torus basis

Disjoint spin conjugations commute with the site generator. The Z
commutation even holds at sites in the closed neighbourhood.
An observable invariant under all the Pauli conjugations on the
neighbourhood has zero image under this generator.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

theorem torusSiteGen_entry (O : Block (Spin (TorusSite d L))) (σ τ : Spin (TorusSite d L)) :
    observableDual (torusSiteGen J h β κ i) O σ τ =
      (if σ i = τ i ∧ torusLoss J h i σ = torusLoss J h i τ then
        isingRate β (torusLoss J h i σ) • O (fullFlip i σ) (fullFlip i τ) else 0) -
      ((isingRate β (torusLoss J h i σ) + isingRate β (torusLoss J h i τ)) / 2) • O σ τ -
      (if σ i = τ i then 0 else 2 * κ : ℝ) • O σ τ := by
  rw [torusSiteGen_dual]
  exact heisenbergSite_apply _ _ _ _ _ (fullFlip_involutive i)
    (fun _ => Function.update_self _ _ _) O σ τ

theorem torusSite_Z_comm (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) (spinAd k true O) =
      spinAd k true (observableDual (torusSiteGen J h β κ i) O) := by
  ext σ τ
  simp only [torusSiteGen_entry, spinAd_Z_apply, fullFlip_agree]
  by_cases he : σ k = τ k
  · simp [he]
  · simp only [he, ↓reduceIte, smul_neg]
    split_ifs <;> abel

theorem torusSiteGen_disjoint (k : TorusSite d L) (hk : k ∉ closedNbr i) (z : Bool)
    (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) (spinAd k z O) =
      spinAd k z (observableDual (torusSiteGen J h β κ i) O) := by
  cases z
  · have hω (σ : Spin (TorusSite d L)) : torusLoss J h i (fullFlip k σ) = torusLoss J h i σ := by
      refine torusLoss_local J h i _ _ fun l hl => ?_
      have hne : l ≠ k := fun eq => hk (eq ▸ hl)
      exact Function.update_of_ne hne _ _
    ext σ τ
    simp only [torusSiteGen_entry, spinAd_X_apply, fullFlip_agree, hω, fullFlip_comm k i]
  · exact torusSite_Z_comm J h β κ i k O

theorem torusSiteGen_kills (O : Block (Spin (TorusSite d L)))
    (hO : ∀ k ∈ closedNbr i, ∀ z, spinAd k z O = O) :
    observableDual (torusSiteGen J h β κ i) O = 0 := by
  ext σ τ
  have hi : i ∈ closedNbr i := Finset.mem_insert_self _ _
  have hx := congrArg (fun M : Block (Spin (TorusSite d L)) => M σ τ) (hO i hi false)
  change spinAd i false O σ τ = O σ τ at hx
  rw [spinAd_X_apply] at hx
  rw [torusSiteGen_entry, hx, Matrix.zero_apply]
  by_cases he : ∀ k ∈ closedNbr i, σ k = τ k
  · simp [he i hi, torusLoss_local J h i σ τ he, add_self_div_two]
  · push Not at he
    obtain ⟨k,hk,hne⟩ := he
    have hz : spinAd k true O σ τ = O σ τ := by rw [hO k hk]
    rw [spinAd_Z_apply, ite_eq_right hne] at hz
    have ho : O σ τ = 0 := neg_eq_self.mp hz
    simp [ho]

end
end IsingStability.Stopped
