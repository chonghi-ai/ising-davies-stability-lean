import Rows29Bound
import Rows29Cube

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d L r : ℕ} {S : Finset (PhaseSite d)} {J β X : ℝ}

theorem shell_bound (hl : 3 ≤ L) (hK : 0 ≤ β*J) (r : ℕ) :
    (1 - test d r (β*J)) * chi d L J β ≤ (2*(r:ℝ)+3)^d := by
  have hu := chi_all hl (Finset.Subset.refl (cube d (r+1))) (zero_in _ _) hK
  rw [phi_test] at hu
  exact hu.trans_eq (by push_cast; ring)

theorem row_limit (hl : 3 ≤ L) (hK : 0 ≤ β*J) (ht : test d r (β*J) < 1)
    (a : TorusSite d L) :
    ∑ j, Susc.corr J β a j ≤ (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) := by
  have hh := shell_bound (d := d) hl hK r
  rw [chi_row hl J β a] at hh
  simp_rw [← periodic_pair]
  rw [le_div_iff₀ (sub_pos.mpr ht),mul_comm]
  exact hh

theorem block_limit (hK : 0 ≤ β*J) (hu : ∃ᶠ L in atTop, chi d L J β ≤ X)
    (A : Finset (PhaseSite d)) :
    ∑ z ∈ A, G (β*J) z ≤ X := by
  have ht : Tendsto (fun r => ∑ z ∈ A, finiteCorr (β*J) (cube d r) 0 z)
      atTop (𝓝 (∑ z ∈ A, G (β*J) z)) := by
    refine tendsto_finsetSum A fun z _ => ?_
    simpa only [sub_zero] using cube_tendsto hK 0 z
  apply le_of_tendsto ht
  filter_upwards [(cubes_exhaust d).eventually (eventually_ge_atTop A)] with n hn
  obtain ⟨L,hL,hc⟩ := frequently_atTop.mp hu (2*n+3)
  have hl : 3 ≤ L := by omega
  have hr : 2*n+1 ≤ L := by omega
  rw [chi_row hl J β (place n hl 0)] at hc
  refine le_trans ?_ hc
  have he := (place_inj d hl hr).mono (show (A : Set (PhaseSite d)) ⊆ cube d n from hn)
  refine (Finset.sum_le_sum (s := A) fun z _ => cube_periodic hK hl hr 0 z).trans ?_
  simp_rw [← periodic_pair]
  rw [← Finset.sum_image he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => pair_nonneg hK _ _ _

theorem summable_sparse (hK : 0 ≤ β*J) (hu : ∃ᶠ L in atTop, chi d L J β ≤ X) :
    Summable (G (d := d) (β*J)) :=
  summable_of_sum_le (limit_nonneg hK) (block_limit hK hu)

theorem sum_sparse (hK : 0 ≤ β*J) (hu : ∃ᶠ L in atTop, chi d L J β ≤ X) :
    ∑' z : PhaseSite d, G (β*J) z ≤ X :=
  le_of_tendsto (summable_sparse hK hu).hasSum (Eventually.of_forall (block_limit hK hu))

end
end IsingStability.Stopped.Susc.Free.SL
