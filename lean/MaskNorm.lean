import RegionMask
import SiteNorm
import PauliActions

/-! # Norm control of the masks and splitting of distinct fields -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical

theorem maskLabel_norm {U W : Type} [Fintype U] [DecidableEq U]
    (p : U → W) (O : Block U) :
    ‖pairMask (fun i j => p i = p j) O‖ ≤ ‖O‖ := by
  have he : pairMask (fun i j => p i = p j) O = labelPinch p (Finset.univ.image p) O := by
    ext i j
    rw [pairMask_apply, labelPinch_image]
  rw [he]
  exact labelPinch_norm _ _ _

theorem spinMask_norm {V : Type} [DecidableEq V] [Fintype V] (k : V) (O : Block (Spin V)) :
    ‖pairMask (fun σ τ : Spin V => σ k ≠ τ k) O‖ ≤ ‖O‖ := by
  have he : (2 : ℝ) • pairMask (fun σ τ : Spin V => σ k ≠ τ k) O = O - spinAd k true O := by
    rw [two_smul]
    ext i j
    rw [Matrix.add_apply,Matrix.sub_apply,pairMask_apply,spinAd_Z_apply]
    by_cases h : i k = j k <;> simp [h]
  have hb := norm_sub_le O (spinAd k true O)
  rw [← he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),spinAd_norm] at hb
  linarith

variable {d L : ℕ}

theorem fieldMask_norm (A : Finset (TorusSite d L)) (i : ↥(activeSites A)) (O : Block (Spin ↥A)) :
    ‖pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
      regionField A σ i ≠ regionField A τ i) O‖ ≤ 2 * ‖O‖ := by
  let p (σ : Spin ↥A) := (regionInside A σ, regionField A σ i)
  have he : pairMask (fun σ τ => regionInside A σ = regionInside A τ ∧
      regionField A σ i ≠ regionField A τ i) O =
      pairMask (fun σ τ => regionInside A σ = regionInside A τ) O -
      pairMask (fun σ τ => p σ = p τ) O := by
    ext u v
    by_cases hi : regionInside A u = regionInside A v <;>
      by_cases hf : regionField A u i = regionField A v i <;>
      simp [pairMask_apply,p,hi,hf]
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (maskLabel_norm _ _) (maskLabel_norm _ _))

theorem regionLoss_ne_field (J h : ℝ) (A : Finset (TorusSite d L))
    (i : ↥(activeSites A)) (σ τ : Spin ↥A) (hJ : 0 < J) (he : regionInside A σ = regionInside A τ)
    (hn : regionField A σ i ≠ regionField A τ i) :
    regionLoss J h A i σ ≠ regionLoss J h A i τ := by
  have hs (s : Spin ↥A) :
      regionLoss J h A i s = torusLoss J h i.val (regionExtend A s) := by
    convert regionLoss_restrict J h A i (regionExtend A s) using 2
    exact (funext (regionExtend_mem A s)).symm
  have hf : graphField torusNbr J h i.val (regionExtend A σ) ≠
      graphField torusNbr J h i.val (regionExtend A τ) := by
    intro hh
    have hsum := mul_left_cancel₀ hJ.ne' (add_right_cancel (show
      J * (∑ j ∈ torusNbr i.val, spinSign (regionExtend A σ j)) + h =
      J * (∑ j ∈ torusNbr i.val, spinSign (regionExtend A τ j)) + h from hh))
    rw [← (torusNbr i.val).sum_inter_add_sum_sdiff (activeSites A),
      ← (torusNbr i.val).sum_inter_add_sum_sdiff (activeSites A)
        (fun j => spinSign (regionExtend A τ j))] at hsum
    have hu : (∑ j ∈ torusNbr i.val ∩ activeSites A, spinSign (regionExtend A σ j)) =
        ∑ j ∈ torusNbr i.val ∩ activeSites A, spinSign (regionExtend A τ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      let k : ↥(activeSites A) := ⟨j,(Finset.mem_inter.mp hj).2⟩
      exact congrArg spinSign ((regionExtend_mem A σ (activeIndex A k)).trans
        ((congrFun he k).trans (regionExtend_mem A τ (activeIndex A k)).symm))
    rw [hu] at hsum
    exact hn (add_left_cancel hsum)
  have hi : regionExtend A σ i.val = regionExtend A τ i.val :=
    (regionExtend_mem A σ (activeIndex A i)).trans
      ((congrFun he i).trans (regionExtend_mem A τ (activeIndex A i)).symm)
  rw [hs,hs,torusLoss,torusLoss,hi]
  cases regionExtend A τ i.val <;> simp [isingLoss,hf]

end
end IsingStability.Stopped

