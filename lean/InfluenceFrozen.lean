import FrozenGibbs
import InfluenceTorus

/-!
# Column sum of the influence on a region with a fixed exterior

The degree count is made on the whole torus. When the two configurations
agree outside the active set, extending the sum over updated sites costs
nothing in the right hand side. No regularity of the region is required.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

theorem torusNbr_sum (hl : 3 ≤ L) (f : TorusSite d L → ℝ) :
    (∑ i, ∑ k ∈ torusNbr i, f k) = 2 * (d:ℝ) * ∑ k, f k := by
  have row (i : TorusSite d L) :
      (∑ k ∈ torusNbr i, f k) = ∑ k, if k ∈ torusNbr i then f k else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [row]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have he : (Finset.univ.filter fun i => k ∈ torusNbr i) = torusNbr k := by
    ext i
    simp [torusNbr_symm k i]
  rw [he,torusNbr_card hl,Nat.cast_mul,Nat.cast_ofNat]

theorem torus_influence_sum (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (x y : Spin (TorusSite d L)) :
    (∑ i, |torusProb J h β i y - torusProb J h β i x|) ≤
      (2*(d:ℝ)*influenceMax d J h β) * ∑ i, (if y i ≠ x i then (1:ℝ) else 0) := by
  refine (Finset.sum_le_sum fun i _ => torus_influence_max hl J h β hJ hβ i y x).trans ?_
  rw [← Finset.mul_sum, torusNbr_sum hl]
  exact le_of_eq (by ring)

theorem frozenProb_mono (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (i : ↥I) :
    Monotone (frozenProb J h β I τ i) := by
  intro x y hxy
  apply torusProb_mono J h β hJ hβ i.val
  intro k
  by_cases hk : k ∈ I
  · rw [supportPatch_pos _ _ _ _ hk, supportPatch_pos _ _ _ _ hk]
    exact hxy _
  · rw [supportPatch_neg _ _ _ _ hk, supportPatch_neg _ _ _ _ hk]

theorem frozen_disagreement_sum (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
    (x y : Spin ↥I) :
    (∑ k, if supportPatch (fun i => i ∈ I) τ y k ≠
      supportPatch (fun i => i ∈ I) τ x k then (1:ℝ) else 0) =
      ∑ i, (if y i ≠ x i then (1:ℝ) else 0) := by
  rw [← Finset.sum_subset (Finset.subset_univ I), ← Finset.sum_coe_sort]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [supportPatch_pos _ _ _ _ i.property, supportPatch_pos _ _ _ _ i.property]
  · intro k _ hk
    rw [supportPatch_neg _ _ _ _ hk, supportPatch_neg _ _ _ _ hk, ite_eq_right (not_not.mpr rfl)]

theorem frozen_influence_sum (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (x y : Spin ↥I) :
    (∑ i, |frozenProb J h β I τ i y - frozenProb J h β I τ i x|) ≤
      (2*(d:ℝ)*influenceMax d J h β) * ∑ i, (if y i ≠ x i then (1:ℝ) else 0) := by
  have ht := torus_influence_sum hl J h β hJ hβ (supportPatch (fun k => k ∈ I) τ x)
    (supportPatch (fun k => k ∈ I) τ y)
  rw [frozen_disagreement_sum] at ht
  apply le_trans _ ht
  unfold frozenProb
  rw [Finset.sum_coe_sort I (fun k => |torusProb J h β k (supportPatch (fun j => j ∈ I) τ y) -
    torusProb J h β k (supportPatch (fun j => j ∈ I) τ x)|)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => abs_nonneg _)

end
end IsingStability.Stopped

