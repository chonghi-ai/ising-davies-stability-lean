import RegionChannel

/-! # A finite Kraus representation for the two regional limits

The label space itself may be infinite. Only the image of p is used.
A Kraus operator selects one input sector and writes one active spin
configuration with square-root conditional Gibbs amplitude.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Classical Matrix
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

def regionKraus (c : W) (y : Spin ↥(activeSites A)) : Block (Spin ↥A) :=
  Matrix.of fun ν σ => if p σ = c then
    if regionWrite A σ y = ν then
      (Real.sqrt (frozenGibbs J h β (activeSites A) (regionExtend A σ) y) : ℂ) else 0 else 0

theorem regionKraus_entry (hl : 3 ≤ L) (hm : SectorMatch κ A p)
    (c : W) (y : Spin ↥(activeSites A)) (O : Block (Spin ↥A)) (σ τ : Spin ↥A) :
    let K := regionKraus J h β A p c y
    (Kᴴ * O * K) σ τ = if p σ = c ∧ p τ = c then
      frozenGibbs J h β (activeSites A) (regionExtend A σ) y •
        O (regionWrite A σ y) (regionWrite A τ y) else 0 := by
  intro K
  by_cases hs : p σ = c
  · by_cases ht : p τ = c
    · have he := frozenGibbs_of_field J h β (activeSites A) (regionExtend A τ)
        (regionExtend A σ) (hm τ σ (ht.trans hs.symm)).2.1 hl
      simp [K,Matrix.mul_apply,Matrix.conjTranspose_apply,regionKraus,hs,ht,he,ite_mul,mul_ite,
        Complex.real_smul]
      rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (frozenGibbs_nonneg _ _ _ _ _ _)]
    · simp [K,Matrix.mul_apply,regionKraus,ht]
  · simp [K,Matrix.mul_apply,regionKraus,hs]

theorem sectorTest_kraus (hl : 3 ≤ L) (hm : SectorMatch κ A p) (O : Block (Spin ↥A)) :
    sectorTest J h β A p O =
      ∑ c ∈ Finset.univ.image p, ∑ y, (regionKraus J h β A p c y)ᴴ * O *
        regionKraus J h β A p c y := by
  ext σ τ
  simp only [sectorTest_apply,Matrix.sum_apply,regionKraus_entry J h β κ A p hl hm]
  rw [Finset.sum_eq_single_of_mem (p σ) (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  · by_cases he : p σ = p τ
    · simp [he]
    · simp [he,Ne.symm he]
  · intro c _ hne
    simp [Ne.symm hne]

theorem regionXi_kraus (hl : 3 ≤ L) (hm : SectorMatch κ A p) (M : Block (Spin ↥A)) :
    regionXi J h β A p M =
      ∑ c ∈ Finset.univ.image p, ∑ y, regionKraus J h β A p c y * M *
        (regionKraus J h β A p c y)ᴴ := by
  apply matrixTrace_separates
  intro O
  rw [matrixTrace_mul_comm O,regionXi_trace,sectorTest_kraus J h β κ A p hl hm]
  simp only [Matrix.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => ?_
  let K := regionKraus J h β A p c y
  rw [← Matrix.mul_assoc M,matrixTrace_mul_comm _ K,matrixTrace_mul_comm O]
  simp only [K,Matrix.mul_assoc]


theorem regionKraus_unital (hm : SectorMatch κ A p) :
    sectorTest J h β A p 1 = 1 := by
  ext σ τ
  rw [sectorTest_apply]
  by_cases he : σ = τ
  · subst τ
    simp [Complex.real_smul,← Complex.ofReal_sum,frozenGibbs_sum]
  rw [Matrix.one_apply_ne he]
  split
  · next hs =>
    refine Finset.sum_eq_zero fun y _ => ?_
    have hn : regionWrite A σ y ≠ regionWrite A τ y := by
      intro hh
      apply he
      funext k
      by_cases hk : k.val ∈ activeSites A
      · exact congrFun (hm σ τ hs).1 ⟨k.val,hk⟩
      have hh' := congrFun hh k
      rwa [regionWrite,regionWrite,regionJoin_boundary _ _ _ _ hk,regionJoin_boundary _ _ _ _ hk,
        regionExtend_mem,regionExtend_mem] at hh'
    rw [Matrix.one_apply_ne hn,smul_zero]
  · rfl

theorem regionKraus_complete (hl : 3 ≤ L) (hm : SectorMatch κ A p) :
    (∑ c ∈ Finset.univ.image p, ∑ y, (regionKraus J h β A p c y)ᴴ *
      regionKraus J h β A p c y) = 1 := by
  have he := regionKraus_unital J h β κ A p hm
  rw [sectorTest_kraus J h β κ A p hl hm] at he
  simpa only [Matrix.mul_one] using he

theorem regionKraus_preserves_trace (hm : SectorMatch κ A p) (M : Block (Spin ↥A)) :
    matrixTrace _ (regionXi J h β A p M) = matrixTrace _ M := by
  have he := regionXi_trace J h β A p M 1
  rwa [regionKraus_unital J h β κ A p hm,Matrix.mul_one,Matrix.mul_one] at he

end
end IsingStability.Stopped

