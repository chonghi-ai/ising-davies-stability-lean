import MaskNorm

/-! # Telescoping coordinate pinchings

At each step, the previously matched coordinates define a contractive
pinching. This avoids any factor depending on the number of distinct labels.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator Classical

theorem mask_coord_telescope {U K V : Type} [Fintype U] [DecidableEq U] [Fintype K]
    (p : U → K → V) (W : Block U) (b : ℝ)
    (hs : ∀ k, ‖pairMask (fun i j => p i k ≠ p j k) W‖ ≤ b) :
    ‖W - pairMask (fun i j => p i = p j) W‖ ≤ (Fintype.card K : ℝ) * b := by
  let cut (s : Finset K) := pairMask (fun i j => ∀ k ∈ s, p i k = p j k) W
  have hc (s : Finset K) : ‖W - cut s‖ ≤ (s.card : ℝ) * b := by
    induction s using Finset.induction_on with
    | empty =>
      have he : cut ∅ = W := by ext i j; simp [cut, pairMask_apply]
      simp [he]
    | @insert k s hk ih =>
      let label (i : U) (l : ↥s) := p i l.val
      have he : cut s - cut (insert k s) = pairMask (fun i j => label i = label j)
          (pairMask (fun i j => p i k ≠ p j k) W) := by
        ext i j
        have hl : label i = label j ↔ ∀ l ∈ s, p i l = p j l :=
          ⟨fun h l hmem => congrFun h ⟨l,hmem⟩, fun h => funext fun l => h l l.property⟩
        by_cases hp : p i k = p j k <;>
          simp [cut, pairMask_apply, hl, hp, Matrix.sub_apply]
        split_ifs <;> simp_all
      have ht := norm_sub_le_norm_sub_add_norm_sub W (cut s) (cut (insert k s))
      rw [he] at ht
      rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact ht.trans (add_le_add ih ((maskLabel_norm _ _).trans (hs k)))
  have he : cut Finset.univ = pairMask (fun i j => p i = p j) W := by
    ext i j
    simp [cut, pairMask_apply, funext_iff]
  simpa only [he, Finset.card_univ] using hc Finset.univ

variable {d L : ℕ} (A : Finset (TorusSite d L)) (W : Block (Spin ↥A)) (b : ℝ)

theorem region_spin_telescope
    (hs : ∀ k : ↥A, ‖pairMask (fun σ τ : Spin ↥A => σ k ≠ τ k) W‖ ≤ b) :
    ‖W - pairMask (fun σ τ : Spin ↥A => σ = τ) W‖ ≤ (A.card : ℝ) * b := by
  simpa using mask_coord_telescope (fun σ : Spin ↥A => σ) W b hs

theorem region_field_telescope
    (hs : ∀ k : ↥(activeSites A),
      ‖pairMask (fun σ τ : Spin ↥A => σ (activeIndex A k) ≠ τ (activeIndex A k)) W‖ ≤ b)
    (hf : ∀ i : ↥(activeSites A),
      ‖pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
        regionField A σ i ≠ regionField A τ i) W‖ ≤ 2 * b) :
    ‖W - pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
      regionField A σ = regionField A τ) W‖ ≤ 3 * ((activeSites A).card : ℝ) * b := by
  let D := pairMask (fun σ τ => regionInside A σ = regionInside A τ) W
  have h₁ := mask_coord_telescope (regionInside A) W b hs
  have h₂ := mask_coord_telescope (regionField A) D (2 * b) (by
    intro i
    have he : pairMask (fun σ τ => regionField A σ i ≠ regionField A τ i) D =
        pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
          regionField A σ i ≠ regionField A τ i) W := by
      ext u v
      by_cases h : regionInside A u = regionInside A v <;> simp [D,pairMask_apply,h]
    rw [he]
    exact hf i)
  have he : pairMask (fun σ τ => regionField A σ = regionField A τ) D =
      pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧ regionField A σ = regionField A τ) W := by
    ext u v
    by_cases h : regionInside A u = regionInside A v <;> simp [D,pairMask_apply,h]
  rw [he] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub W D _).trans
  refine (add_le_add h₁ h₂).trans ?_
  rw [Fintype.card_coe]
  exact le_of_eq (by ring)

end IsingStability.Stopped
