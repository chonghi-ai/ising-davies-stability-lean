import RegionFlow

/-! # Conditional Gibbs channels determined by their matrix coefficients -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

def regionWrite (σ : Spin ↥A) := regionJoin A (regionExtend A σ)

theorem regionField_join (τ : Spin (TorusSite d L)) (x : Spin ↥(activeSites A)) :
    regionField A (regionJoin A τ x) = frozenField (activeSites A) τ := by
  refine frozenField_of_boundary _ _ A fun i hi => ?_
  obtain ⟨ha,hi'⟩ := Finset.mem_sdiff.mp hi
  exact (regionExtend_mem A _ ⟨i,ha⟩).trans (regionJoin_boundary A τ x _ hi')

def SectorMatch : Prop := ∀ σ τ, p σ = p τ →
  regionInside A σ = regionInside A τ ∧ regionField A σ = regionField A τ ∧ (κ = 0 ∨ σ = τ)

def sectorTest : EndBlock (Spin ↥A) where
  toFun O := Matrix.of fun σ τ => if p σ = p τ then
    ∑ y, frozenGibbs J h β (activeSites A) (regionExtend A σ) y •
      O (regionWrite A σ y) (regionWrite A τ y) else 0
  map_add' O P := by
    ext σ τ
    by_cases e : p σ = p τ <;> simp [e,smul_add,Finset.sum_add_distrib]
  map_smul' c O := by
    ext σ τ
    by_cases e : p σ = p τ <;> simp [e,Finset.smul_sum,mul_left_comm]

theorem sectorTest_apply (O : Block (Spin ↥A)) (σ τ : Spin ↥A) :
    sectorTest J h β A p O σ τ = if p σ = p τ then
    ∑ y, frozenGibbs J h β (activeSites A) (regionExtend A σ) y •
      O (regionWrite A σ y) (regionWrite A τ y) else 0 := rfl

def regionXi : EndBlock (Spin ↥A) := observableDual (sectorTest J h β A p)

theorem regionXi_trace (M O : Block (Spin ↥A)) :
    matrixTrace _ (regionXi J h β A p M * O) = matrixTrace _ (M * sectorTest J h β A p O) := by
  have hc (c : ℂ) (B : Block (Spin ↥A)) :
      sectorTest J h β A p (c • B) = c • sectorTest J h β A p B := by
    ext σ τ
    by_cases e : p σ = p τ <;> simp [sectorTest_apply,e,Finset.mul_sum,mul_left_comm]
  rw [matrixTrace_mul_comm,matrixTrace_mul_comm M,block_decompose O]
  simp only [map_sum, Matrix.sum_mul, hc, Matrix.smul_mul, matrixTrace_csmul,
    matrixTrace_single_mul,regionXi, observableDual_apply]

theorem regionXi_unit (hl : 3 ≤ L) (hm : SectorMatch κ A p) (σ τ : Spin ↥A) :
    regionXi J h β A p (Matrix.single σ τ 1) = if p τ = p σ then
      pairedGibbs J h β A (regionExtend A σ) (regionExtend A τ) else 0 := by
  apply matrixTrace_separates
  intro O
  rw [matrixTrace_mul_comm,regionXi_trace,matrixTrace_single_mul,sectorTest_apply]
  by_cases e : p τ = p σ
  · rw [ite_eq_left e,ite_eq_left e,matrixTrace_mul_comm,pairedGibbs_sum,
      frozenGibbs_of_field J h β (activeSites A) (regionExtend A τ) (regionExtend A σ)
        (hm τ σ e).2.1 hl]
    simp only [Matrix.sum_mul,map_sum,Matrix.smul_mul,map_smul,matrixTrace_single_mul,regionWrite]
  · simp [e]

theorem regionFlow_match (hm : SectorMatch κ A p) (t : ℝ) (O : Block (Spin ↥A))
    (σ τ : Spin ↥A) (e : p σ = p τ) :
    EntryFlow.flow (observableDual (regionSubsystem J h β κ A)) t O σ τ =
      ∑ y, frozenKernel J h β (activeSites A) (regionExtend A σ) t (regionInside A σ) y •
        O (regionWrite A σ y) (regionWrite A τ y) := by
  obtain ⟨hi,hf,hk⟩ := hm σ τ e
  have h' := regionFlow_paired J h β κ A (regionExtend A σ) (regionExtend A τ) hf
    (hk.imp_right (congrArg (regionExtend A))) O t (regionInside A σ)
  rw [regionJoin_self,hi,regionJoin_self,← hi] at h'
  exact h'

end
end IsingStability.Stopped

